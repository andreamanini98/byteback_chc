package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;

import byteback.syntax.chc.ChcClause;
import byteback.syntax.chc.ChcPredicate;
import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;
import byteback.syntax.scene.type.declaration.member.method.body.Vimp;
import byteback.syntax.scene.type.declaration.member.method.body.unit.AssertStmt;
import byteback.syntax.scene.type.declaration.member.method.body.unit.AssumeStmt;
import byteback.syntax.scene.type.declaration.member.method.body.unit.CallStmt;
import byteback.syntax.scene.type.declaration.member.method.body.unit.YieldStmt;
import byteback.syntax.scene.type.declaration.member.method.body.value.ForallExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.ReturnRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.ThrownRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.TypeConstant;
import byteback.syntax.scene.type.declaration.member.method.reference.NewRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.UnitConstant;
import byteback.syntax.chc.ChcDiagnostic;
import soot.ArrayType;
import soot.Local;
import soot.RefType;
import soot.NormalUnitPrinter;
import soot.SootMethod;
import soot.Unit;
import soot.Value;
import soot.jimple.ArrayRef;
import soot.jimple.AssignStmt;
import soot.jimple.GotoStmt;
import soot.jimple.IdentityStmt;
import soot.jimple.IfStmt;
import soot.jimple.InstanceFieldRef;
import soot.jimple.NewArrayExpr;
import soot.jimple.NewMultiArrayExpr;
import soot.jimple.ParameterRef;
import soot.jimple.ThisRef;

/**
 * Translates one Vimp unit of a procedure into its rule group: one goal per safety check
 * (obligation) and one rule per outgoing edge, all built by {@link #emit}. Every clause carries
 * a comment with the method, the unit index, the Vimp text and the source line.
 *
 * Unit k has the predicate P_k (StateLayout); a rule goes from P_k to the predicate of the unit
 * executed next (P_(k+1), a jump target, a callee's entry or first unit, the method's exit, or -
 * in a copy inlined at a call site - the caller's unit after the call).
 */
public class UnitToChcTranslator {

	/** One outgoing edge: extra conditions and the head of the rule. */
	private record Branch(List<SmtTerm> conditions, SmtTerm head) {
	}

	private final ChcContext context;

	private final StateLayout layout;

	/** The summary of the method being translated (null for an inlined copy). */
	private final MethodSummary summary;

	/** For a copy of the method inlined at a call site: where to return to (null otherwise). */
	private final InlineSite site;

	/**
	 * The call site an inlined copy returns to: the caller's layout and its call unit (the copy's
	 * yield leads to the caller's predicate after that unit, see translateInlinedCall).
	 */
	public record InlineSite(StateLayout caller, Unit callUnit, CallStmt call) {
	}

	public UnitToChcTranslator(final ChcContext context, final StateLayout layout, final MethodSummary summary,
			final InlineSite site) {
		this.context = context;
		this.layout = layout;
		this.summary = summary;
		this.site = site;
	}

	/**
	 * Adds the clauses of one unit to the system. Notation in the comments below: s is the source
	 * state (all components are clause variables), P_k the predicate of this unit, P_next the
	 * predicate of the following unit, s[x := t] the state s with component x replaced by t.
	 */
	public void translate(final Unit unit) {
		final State source = layout.freshState();
		final var fresh = new FreshVars();
		final ValueToChcTranslator values = ValueToChcTranslator.forState(context, layout, source, fresh);

		// x := @parameterK          P_k(s) => P_next(s[x := %pK])
		// x := @this                P_k(s) => P_next(s[x := %this])
		if (unit instanceof final IdentityStmt identity) {
			if (!(identity.getLeftOp() instanceof final Local local)) {
				throw new ChcTranslationException("Unsupported identity statement " + unit);
			}

			final StateComponent input;

			if (identity.getRightOp() instanceof final ParameterRef parameter) {
				input = layout.parameter(parameter.getIndex());
			} else if (identity.getRightOp() instanceof ThisRef) {
				input = layout.receiver();
			} else {
				throw new ChcTranslationException("Unsupported identity statement " + unit);
			}

			final StateComponent target = layout.local(local);
			final SmtTerm value = ValueToChcTranslator.coerce(source.get(input), target.sort());
			emit(unit, source, Translation.of(null), List.of(next(unit, source.with(target, value))));
			return;
		}

		// x = e, a[i] = e, x = newarray ...       see translateAssign
		if (unit instanceof final AssignStmt assign) {
			translateAssign(unit, assign, source, values, fresh);
			return;
		}

		// assume c                  P_k(s), c => P_next(s)     (no goal for c itself)
		if (unit instanceof final AssumeStmt assume) {
			final Translation condition = values.toBool(values.translate(assume.getCondition()));
			emit(unit, source, condition, List.of(next(unit, source, condition.term())));
			return;
		}

		// assert c                  goal P_k(s), not c => false;  rule P_k(s), c => P_next(s)
		if (unit instanceof final AssertStmt assertStmt) {
			translateAssert(unit, assertStmt, source, values, fresh);
			return;
		}

		// if c goto T                P_k(s), c => P_T(s)   and   P_k(s), not c => P_next(s)
		if (unit instanceof final IfStmt ifStmt) {
			final Translation condition = values.toBool(values.translate(ifStmt.getCondition()));
			final ChcPredicate target = layout.predicateOf(ifStmt.getTarget());
			emit(unit, source, condition, List.of(
					new Branch(List.of(condition.term()), source.applyTo(target)),
					next(unit, source, Smt.not(condition.term()))));
			return;
		}

		// goto T                    P_k(s) => P_T(s)     (a backward jump closes a loop)
		if (unit instanceof final GotoStmt gotoStmt) {
			final ChcPredicate target = layout.predicateOf(gotoStmt.getTarget());
			emit(unit, source, Translation.of(null), List.of(new Branch(List.of(), source.applyTo(target))));
			return;
		}

		// yield (method return)     postcondition goals; rule to the exit summary
		if (unit instanceof YieldStmt) {
			translateYield(unit, source, fresh);
			return;
		}

		// call x, @thrown := m(a)   precondition goals; rules to entry_m and from exit_m
		if (unit instanceof final CallStmt call) {
			translateCall(unit, call, source, values, fresh);
			return;
		}

		throw new ChcTranslationException("Unsupported statement " + unit + " (" + unit.getClass().getSimpleName() + ")");
	}

	/**
	 * Assignments, by kind of target:
	 *   a[i] = e          array model write (contents change, checks null/bounds)
	 *   p.f = e           object model write (heap.write, check null)
	 *   thrown = unit     (Vimp "@thrown = unit") %thr := false
	 *   return = e        (Vimp "@return = e")    %ret := e
	 *   x = newarray      array model allocation (heap changes)
	 *   x = newmultiarray MultiArrayAllocator (map model; every sub-array allocated)
	 *   x = y (arrays)    array model copy (split: address and contents; map: address)
	 *   x = e             x := e, with the checks of e as goals
	 */
	private void translateAssign(final Unit unit, final AssignStmt assign, final State source,
			final ValueToChcTranslator values, final FreshVars fresh) {
		final Value left = assign.getLeftOp();
		final Value right = assign.getRightOp();

		if (left instanceof final ArrayRef arrayRef) {
			final ArrayModel.Effect effect = context.arrays().write(arrayRef, right, source, values);
			emit(unit, source, effect.translation(), List.of(next(unit, effect.target())));
			return;
		}

		if (left instanceof final InstanceFieldRef fieldRef) {
			final ArrayModel.Effect effect = context.objects().writeField(fieldRef, right, source, values);
			emit(unit, source, effect.translation(), List.of(next(unit, effect.target())));
			return;
		}

		if (left instanceof ThrownRef) {
			if (!(Vimp.v().unnest(right) instanceof UnitConstant)) {
				throw new ChcTranslationException("Throwing exceptions is not supported: " + unit);
			}

			emit(unit, source, Translation.of(null), List.of(next(unit, source.with(layout.thrown(), Smt.FALSE))));
			return;
		}

		if (left instanceof ReturnRef) {
			final Translation value = values.coerce(values.translate(right), layout.returnValue().sort());
			emit(unit, source, value, List.of(next(unit, source.with(layout.returnValue(), value.term()))));
			return;
		}

		if (left instanceof final Local local) {
			if (right instanceof final NewArrayExpr newArray) {
				final ArrayModel.Effect effect = context.arrays().allocate(local, newArray, source, values);
				emit(unit, source, effect.translation(), List.of(next(unit, effect.target())));
				return;
			}

			if (Vimp.v().unnest(right) instanceof final NewMultiArrayExpr newMultiArray) {
				translateMultiArray(unit, local, newMultiArray, source, values, fresh);
				return;
			}

			if (local.getType() instanceof ArrayType) {
				final ArrayModel.Effect effect = context.arrays().copy(local, right, source, values);
				emit(unit, source, effect.translation(), List.of(next(unit, effect.target())));
				return;
			}

			final StateComponent component = layout.local(local);
			final Translation value = values.coerce(values.translate(right), component.sort());
			emit(unit, source, value, List.of(next(unit, source.with(component, value.term()))));
			return;
		}

		throw new ChcTranslationException("Unsupported assignment " + unit);
	}

	/**
	 * assert c: the assertion is one more obligation, so its goal is "not c" and the rule continues
	 * assuming c. assert (forall k. c): the bound variables become clause variables of the goal
	 * (P_k(s) and not c[k] => false is exactly "some k violates c"); the rule continues without
	 * assuming the quantified fact (a clause body cannot contain a quantifier). Obligations under
	 * the quantifier (e.g. bounds of a[k]) are not checked: like ByteBack's own encoding, a
	 * specification reads arbitrary values out of bounds.
	 */
	private void translateAssert(final Unit unit, final AssertStmt assertStmt, final State source,
			final ValueToChcTranslator values, final FreshVars fresh) {
		final Value condition = Vimp.v().unnest(assertStmt.getCondition());

		if (condition instanceof final ForallExpr forall) {
			final var bindings = new HashMap<Local, SmtTerm>();

			for (final Local binding : forall.getBindings()) {
				bindings.put(binding, fresh.var("k_" + binding.getName(), ChcTypes.sortOf(binding.getType())));
			}

			// Each quantified local becomes a fresh clause variable "%k_<name>N" of the goal.
			final Translation body = values.withBound(bindings).toBool(values.withBound(bindings).translate(forall.getValue()));
			final Translation checked = new Translation(null, body.guards(), List.of())
					.withObligation(body.term(), "assert forall");
			emitGoalsOnly(unit, source, checked);
			emit(unit, source, Translation.of(null), List.of(next(unit, source)));
			return;
		}

		final Translation translation = values.toBool(values.translate(condition));
		emit(unit, source, translation.withObligation(translation.term(), "assert"), List.of(next(unit, source)));
	}

	/**
	 * yield: the postconditions are checked, then the method exits:
	 *   goal  P_k(s), not post_i(s) => false                     (one per postcondition)
	 *   rule  P_k(s), post(s) => exit_m([%this,] %p, G_in, [%ret,] %thr, G)
	 * The postconditions are evaluated with the parameters' values at entry (%p), as in Java a
	 * contract refers to the arguments, not to the (possibly reassigned) parameter locals.
	 */
	private void translateYield(final Unit unit, final State source, final FreshVars fresh) {
		final List<SmtTerm> parameters = layout.inputs().stream().map(source::get).toList();
		final SmtTerm returnValue = layout.hasReturnValue() ? source.get(layout.returnValue()) : null;
		final ValueToChcTranslator contract = ValueToChcTranslator.forContract(context, layout.method(), parameters,
				returnValue, source.get(layout.heap()), source.get(layout.thrown()), fresh);
		final Translation postconditions = ContractTranslator.asObligations(
				ContractTranslator.postconditions(layout.method()), contract, "postcondition");

		final var exitArguments = new ArrayList<>(parameters);
		layout.global().inComponents().forEach((component) -> exitArguments.add(source.get(component)));

		if (returnValue != null) {
			exitArguments.add(returnValue);
		}

		exitArguments.add(source.get(layout.thrown()));
		layout.global().components().forEach((component) -> exitArguments.add(source.get(component)));

		final SmtTerm head = site == null ? summary.exit().apply(exitArguments) : returnToCaller(source, returnValue);
		emit(unit, source, postconditions, List.of(new Branch(List.of(), head)));
	}

	/**
	 * The head of the yield rule of an inlined copy: the caller's predicate after the call, with
	 * the caller's state rebuilt from the frame, the globals as the callee left them, the call
	 * target x := %ret and the caller's %thr := the callee's %thr.
	 */
	private SmtTerm returnToCaller(final State source, final SmtTerm returnValue) {
		final StateLayout caller = site.caller();
		final var values = new HashMap<StateComponent, SmtTerm>();

		for (final StateComponent component : caller.components()) {
			values.put(component, layout.global().components().contains(component) ? source.get(component)
					: source.get(layout.frameOf(component)));
		}

		values.put(caller.thrown(), source.get(layout.thrown()));

		for (final Value target : site.call().getTargets()) {
			if (target instanceof final Local local) {
				final StateComponent component = caller.local(local);
				values.put(component, ValueToChcTranslator.coerce(returnValue, component.sort()));
			}
		}

		final Unit next = caller.method().getActiveBody().getUnits().getSuccOf(site.callUnit());

		return caller.state(values).applyTo(caller.predicateOf(next));
	}

	/**
	 * call [x,] @thrown := m(a_1 .. a_n). Special cases first: "new C" (translateNew) and
	 * java.lang.Object.<init>() (no effect). Otherwise the arguments (the receiver first for an
	 * instance method) are evaluated, then come the checks of the call: "null receiver of m" for an
	 * instance method, and m's preconditions. A non-recursive m is then inlined
	 * (translateInlinedCall); a recursive m (or any m with --no-chc-inline) goes through its
	 * summaries:
	 *   goal  P_k(s), checks of the arguments, not pre_i(a)            => false   (per precondition)
	 *   rule  P_k(s), ..., pre(a)                                       => entry_m(a, G)
	 *   rule  P_k(s), ..., pre(a), exit_m(a, G, r, th, G')              => P_(k+1)(s[x := r, thr := th, G := G'])
	 */
	private void translateCall(final Unit unit, final CallStmt call, final State source,
			final ValueToChcTranslator values, final FreshVars fresh) {
		// call x, @thrown := (new @C): allocation of an object (milestone C), not a method call.
		if (call.getInvokeExpr().getMethodRef() instanceof NewRef) {
			translateNew(unit, call, source);
			return;
		}

		final SootMethod callee = call.getInvokeExpr().getMethod();

		// java.lang.Object.<init>() (the super() call ending every constructor chain) does nothing.
		if (isObjectConstructor(callee)) {
			emit(unit, source, Translation.of(null), List.of(next(unit, source.with(layout.thrown(), Smt.FALSE))));
			return;
		}

		// The inputs of the callee: the receiver first (instance methods), then the parameters.
		final var inputSorts = new ArrayList<SmtSort>();

		if (!callee.isStatic()) {
			inputSorts.add(SmtSort.ADDR);
		}

		callee.getParameterTypes().forEach((type) -> inputSorts.add(ChcTypes.sortOf(type)));

		final var parts = new ArrayList<Translation>();
		final var arguments = new ArrayList<SmtTerm>();

		for (int i = 0; i < call.getInvokeExpr().getArgCount(); i++) {
			final Translation argument = values.coerce(values.translate(call.getInvokeExpr().getArg(i)),
					inputSorts.get(i));
			parts.add(argument);
			arguments.add(argument.term());
		}

		// Instance call: after evaluating the receiver and the arguments, the JVM checks that the
		// receiver is not null (NullPointerException): obligation "null receiver of m". The call is
		// resolved statically (the support checker rejects calls that an override could intercept).
		if (!callee.isStatic()) {
			parts.add(Translation.of(null).withObligation(
					context.objects().nonNull(callee.getDeclaringClass(), arguments.get(0), source.get(layout.heap())),
					"null receiver of " + callee.getName()));
		}

		// The callee's preconditions, evaluated on the actual arguments and the current heap, are
		// obligations of the call: each becomes a "precondition of m" goal.
		final ValueToChcTranslator contract = ValueToChcTranslator.forContract(context, callee, arguments, null,
				source.get(layout.heap()), null, fresh);
		parts.add(ContractTranslator.asObligations(ContractTranslator.preconditions(callee), contract,
				"precondition of " + callee.getName()));
		final Translation all = Translation.combine(null, parts);

		if (context.inlines(callee)) {
			translateInlinedCall(unit, call, callee, source, all, arguments, fresh);
			return;
		}

		final MethodSummary calleeSummary = context.shared(callee);
		final List<SmtTerm> globals = layout.global().components().stream().map(source::get).toList();
		final var entryArguments = new ArrayList<SmtTerm>(arguments);
		entryArguments.addAll(globals);

		final var exitArguments = new ArrayList<SmtTerm>(arguments);
		exitArguments.addAll(globals);
		final SmtTerm result = calleeSummary.hasReturnValue() ? fresh.var("r", calleeSummary.returnSort()) : null;

		if (result != null) {
			exitArguments.add(result);
		}

		// The callee's outputs are fresh variables, constrained only by the exit summary:
		// %r (result), %th (exception thrown?), and one new value per global (the heap after).
		final SmtTerm thrown = fresh.var("th", SmtSort.BOOL);
		exitArguments.add(thrown);
		State target = source.with(layout.thrown(), thrown);

		for (final StateComponent component : layout.global().components()) {
			final SmtTerm after = fresh.var(component.name().replace("%", "").replace("|", "") + "_", component.sort());
			exitArguments.add(after);
			target = target.with(component, after);
		}

		// Targets: "call x, @thrown := m(...)" assigns the result to x; @thrown is already set above.
		for (final Value targetValue : call.getTargets()) {
			if (targetValue instanceof final Local local) {
				if (result == null) {
					throw new ChcTranslationException("Call result assigned from a void method: " + unit);
				}

				final StateComponent component = layout.local(local);
				target = target.with(component, ValueToChcTranslator.coerce(result, component.sort()));
			} else if (!(targetValue instanceof ThrownRef)) {
				throw new ChcTranslationException("Unsupported call target " + targetValue + " in " + unit);
			}
		}

		emit(unit, source, all, List.of(
				new Branch(List.of(), calleeSummary.entry().apply(entryArguments)),
				new Branch(List.of(calleeSummary.exit().apply(exitArguments)),
						layout.predicateOf(successor(unit)).apply(stateArguments(target)))));
	}

	/**
	 * call [x,] @thrown := m(a_1 .. a_n) with m not recursive: m is inlined. A copy of m is
	 * translated for this call site (copy id c, predicates "m[c]@k"), whose state is m's own
	 * state followed by the frame: the caller's non-global components (StateLayout). Then
	 *   goal  P_k(s), checks of the arguments, not pre_i(a)          => false   (as for summaries)
	 *   rule  P_k(s), ..., pre(a)  => m[c]@0(G, G_in := G, thr := false, inputs := a,
	 *                                        locals := fresh, frame := s)
	 *   (m's units, with the frame carried unchanged)
	 *   rule  m[c]@yield(t), post(t) => P_(k+1)(frame of t, G := G of t, x := %ret of t,
	 *                                          thr := %thr of t)
	 * Unlike a summary (P_k(s), exit_m(..) => P_(k+1)(..)), every clause is linear: the solver
	 * never has to find one input/output relation of m, valid for every caller, and expressing
	 * which heap cells m leaves unchanged (a frame property that quantifier-free interpolants
	 * cannot state). Measured on chc-tests: three constructor calls in a row went from a timeout
	 * to well under a second. Recursive methods cannot be unfolded and keep their summaries.
	 */
	private void translateInlinedCall(final Unit unit, final CallStmt call, final SootMethod callee,
			final State source, final Translation checks, final List<SmtTerm> arguments, final FreshVars fresh) {
		final var calleeLayout = new StateLayout(callee, context.newCopy(callee), layout, context.global(),
				context.arrays(), context.system());
		final var values = new HashMap<StateComponent, SmtTerm>();
		int input = 0;

		for (final StateComponent component : calleeLayout.components()) {
			final SmtTerm value = switch (component.kind()) {
				case HEAP, GLOBAL -> source.get(component);
				case GLOBAL_IN -> source.get((StateComponent) component.key());
				case THROWN -> Smt.FALSE;
				case RECEIVER, PARAMETER -> arguments.get(input++);
				case FRAME -> source.get((StateComponent) component.key());
				case RETURN, LOCAL, LOCAL_CONTENTS -> fresh.var("u", component.sort());
			};
			values.put(component, value);
		}

		final Unit first = callee.getActiveBody().getUnits().getFirst();
		final SmtTerm head = calleeLayout.state(values).applyTo(calleeLayout.predicateOf(first));
		emit(unit, source, checks, List.of(new Branch(List.of(), head)));

		new MethodToChcTranslator(context).translateInlined(calleeLayout, new InlineSite(layout, unit, call));
	}

	/**
	 * call x, @thrown := (new @C)    P_k(s) => P_next(s[h := h', x := a, thr := false])
	 * with (h', a) the result of heap.alloc of a C object with default field values (ObjectModel).
	 */
	private void translateNew(final Unit unit, final CallStmt call, final State source) {
		Local target = null;

		for (final Value value : call.getTargets()) {
			if (value instanceof final Local local) {
				target = local;
			}
		}

		if (target == null || !(call.getInvokeExpr().getArg(0) instanceof final TypeConstant constant)
				|| !(constant.type instanceof final RefType refType)) {
			throw new ChcTranslationException("Unsupported allocation " + unit);
		}

		final State result = context.objects().allocate(target, refType.getSootClass(), source, layout);
		emit(unit, source, Translation.of(null), List.of(next(unit, result)));
	}

	/** True for java.lang.Object.<init>(), which has no effect. */
	static boolean isObjectConstructor(final SootMethod method) {
		return method.getName().equals("<init>") && method.getDeclaringClass().getName().equals("java.lang.Object");
	}

	/**
	 * x = newmultiarray (T)[d1]..[dj]: the sizes are evaluated and checked ("negsize" for each,
	 * in order), then MultiArrayAllocator allocates every sub-array, either in the clause of this
	 * unit (constant sizes) or with an allocation loop of extra predicates (symbolic sizes).
	 */
	private void translateMultiArray(final Unit unit, final Local local, final NewMultiArrayExpr expression,
			final State source, final ValueToChcTranslator values, final FreshVars fresh) {
		if (!(context.arrays() instanceof final MapArrayModel map)) {
			throw new ChcTranslationException("Multidimensional arrays need the map array model: " + unit);
		}

		final var sizes = new ArrayList<Translation>();

		for (final Value size : expression.getSizes()) {
			final Translation translation = values.toInt(values.translate(size));
			sizes.add(translation.withObligation(Smt.ge(translation.term(), Smt.ZERO), "negsize"));
		}

		final Translation checks = Translation.combine(null, sizes);
		final List<SmtTerm> sizeTerms = sizes.stream().map(Translation::term).toList();
		final var allocator = new MultiArrayAllocator(context, layout, map, layout.indexOf(unit), comment(unit));
		final MultiArrayAllocator.Start start = allocator.allocate(local, (ArrayType) expression.getBaseType(),
				sizeTerms, source, successor(unit), fresh);

		emit(unit, source, new Translation(null, concat(checks.guards(), start.guards()), checks.obligations()),
				List.of(new Branch(List.of(), start.head())));
	}

	private static List<SmtTerm> concat(final List<SmtTerm> a, final List<SmtTerm> b) {
		final var result = new ArrayList<SmtTerm>(a);
		result.addAll(b);

		return result;
	}

	/** The values of all components of a state, in predicate argument order. */
	private List<SmtTerm> stateArguments(final State state) {
		return layout.components().stream().map(state::get).toList();
	}

	/** The unit executed next when control falls through (not a jump target). */
	private Unit successor(final Unit unit) {
		final Unit successor = layout.method().getActiveBody().getUnits().getSuccOf(unit);

		if (successor == null) {
			throw new ChcTranslationException("Unit falls off the end of " + layout.method().getSignature() + ": " + unit);
		}

		return successor;
	}

	/** The fall-through edge: to P_next with the given target state, under the given conditions. */
	private Branch next(final Unit unit, final State target, final SmtTerm... conditions) {
		return new Branch(List.of(conditions), target.applyTo(layout.predicateOf(successor(unit))));
	}

	// ---------------------------------------------------------------------------------------------
	// Clause construction
	// ---------------------------------------------------------------------------------------------

	/**
	 * The common pattern of every unit:
	 *   goal j : P_k(s), guards, o_1 .. o_(j-1), not o_j  => false        (one per obligation)
	 *   rule   : P_k(s), guards, o_1 .. o_n, branch conditions => head    (one per branch)
	 */
	private void emit(final Unit unit, final State source, final Translation translation,
			final List<Branch> branches) {
		final SmtTerm at = source.applyTo(layout.predicateOf(unit));
		final String comment = comment(unit);
		final List<SmtTerm> holding = emitGoals(unit, at, translation, comment);

		for (final Branch branch : branches) {
			final var body = new ArrayList<SmtTerm>();
			body.add(at);
			body.addAll(translation.guards());
			body.addAll(holding);
			body.addAll(branch.conditions());
			context.system().addClause(ChcClause.rule(body, branch.head(), comment));
		}
	}

	/** Goals without rules: used by "assert forall", whose rule must not assume the obligation. */
	private void emitGoalsOnly(final Unit unit, final State source, final Translation translation) {
		emitGoals(unit, source.applyTo(layout.predicateOf(unit)), translation, comment(unit));
	}

	/** Emits one goal per obligation; returns the obligations (which hold on the normal path). */
	private List<SmtTerm> emitGoals(final Unit unit, final SmtTerm at, final Translation translation,
			final String comment) {
		final var holding = new ArrayList<SmtTerm>();

		for (final Translation.Obligation obligation : translation.obligations()) {
			final var body = new ArrayList<SmtTerm>();
			body.add(at);
			body.addAll(translation.guards());
			body.addAll(holding);
			body.add(Smt.not(obligation.condition()));
			context.system().addClause(ChcClause.goal(body, comment + "  [goal: " + obligation.kind() + "]"));
			holding.add(obligation.condition());
		}

		return holding;
	}

	/** "Class.method #k: <Vimp text>   (-> #target)   [line n]": the comment of every clause of the unit. */
	private String comment(final Unit unit) {
		final int lineNumber = ChcDiagnostic.line(unit);
		final String line = lineNumber < 0 ? "" : "   [line " + lineNumber + "]";
		String target = "";

		if (unit instanceof final IfStmt ifStmt) {
			target = "   (-> #" + layout.indexOf(ifStmt.getTarget()) + ")";
		} else if (unit instanceof final GotoStmt gotoStmt) {
			target = "   (-> #" + layout.indexOf(gotoStmt.getTarget()) + ")";
		}

		return MethodToChcTranslator.name(layout) + " #" + layout.indexOf(unit) + ": " + text(unit) + target + line;
	}

	/** The Vimp text of a unit (Vimp statements only render through a UnitPrinter). */
	private String text(final Unit unit) {
		final var unitPrinter = new NormalUnitPrinter(layout.method().getActiveBody());
		unitPrinter.startUnit(unit);
		unit.toString(unitPrinter);
		unitPrinter.endUnit(unit);

		return unitPrinter.output().toString().replaceAll("\\s+", " ").trim();
	}

}
