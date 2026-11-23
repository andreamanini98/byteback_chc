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
import byteback.syntax.scene.type.declaration.member.method.body.value.UnitConstant;
import byteback.syntax.chc.ChcDiagnostic;
import soot.ArrayType;
import soot.Local;
import soot.NormalUnitPrinter;
import soot.SootMethod;
import soot.Unit;
import soot.Value;
import soot.jimple.ArrayRef;
import soot.jimple.AssignStmt;
import soot.jimple.GotoStmt;
import soot.jimple.IdentityStmt;
import soot.jimple.IfStmt;
import soot.jimple.NewArrayExpr;
import soot.jimple.ParameterRef;

/**
 * Translates one Vimp unit of a procedure into its rule group: one goal per safety check
 * (obligation) and one rule per outgoing edge, all built by {@link #emit}. Every clause carries
 * a comment with the method, the unit index, the Vimp text and the source line.
 *
 * Unit k has the predicate P_k (StateLayout); a rule goes from P_k to the predicate of the unit
 * executed next (P_(k+1), a jump target, a callee's entry, or the method's exit).
 */
public class UnitToChcTranslator {

	/** One outgoing edge: extra conditions and the head of the rule. */
	private record Branch(List<SmtTerm> conditions, SmtTerm head) {
	}

	private final ChcContext context;

	private final StateLayout layout;

	private final MethodSummary summary;

	public UnitToChcTranslator(final ChcContext context, final StateLayout layout, final MethodSummary summary) {
		this.context = context;
		this.layout = layout;
		this.summary = summary;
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
		if (unit instanceof final IdentityStmt identity) {
			if (!(identity.getRightOp() instanceof final ParameterRef parameter)
					|| !(identity.getLeftOp() instanceof final Local local)) {
				throw new ChcTranslationException("Unsupported identity statement " + unit);
			}

			final StateComponent target = layout.local(local);
			final SmtTerm value = ValueToChcTranslator.coerce(source.get(layout.parameter(parameter.getIndex())),
					target.sort());
			emit(unit, source, Translation.of(null), List.of(next(unit, source.with(target, value))));
			return;
		}

		// x = e, a[i] = e, x = newarray ...       see translateAssign
		if (unit instanceof final AssignStmt assign) {
			translateAssign(unit, assign, source, values);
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
	 *   a[i] = e        array model write (contents change, checks null/bounds)
	 *   thrown = unit   (Vimp "@thrown = unit") %thr := false
	 *   return = e      (Vimp "@return = e")    %ret := e
	 *   x = newarray    array model allocation (heap changes)
	 *   x = y (arrays)  array model copy (address and contents)
	 *   x = e           x := e, with the checks of e as goals
	 */
	private void translateAssign(final Unit unit, final AssignStmt assign, final State source,
			final ValueToChcTranslator values) {
		final Value left = assign.getLeftOp();
		final Value right = assign.getRightOp();

		if (left instanceof final ArrayRef arrayRef) {
			final ArrayModel.Effect effect = context.arrays().write(arrayRef, right, source, values);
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

			if (local.getType() instanceof ArrayType) {
				final State target = context.arrays().copy(local, right, source, values);
				emit(unit, source, Translation.of(null), List.of(next(unit, target)));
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
	 *   rule  P_k(s), post(s) => exit_m(%p, %h_in, [%ret,] %thr, %h)
	 * The postconditions are evaluated with the parameters' values at entry (%p), as in Java a
	 * contract refers to the arguments, not to the (possibly reassigned) parameter locals.
	 */
	private void translateYield(final Unit unit, final State source, final FreshVars fresh) {
		final List<SmtTerm> parameters = layout.parameters().stream().map(source::get).toList();
		final SmtTerm returnValue = layout.hasReturnValue() ? source.get(layout.returnValue()) : null;
		final ValueToChcTranslator contract = ValueToChcTranslator.forContract(context, parameters, returnValue,
				source.get(layout.heap()), source.get(layout.thrown()), fresh);
		final Translation postconditions = ContractTranslator.asObligations(
				ContractTranslator.postconditions(layout.method()), contract, "postcondition");

		final var exitArguments = new ArrayList<>(parameters);
		layout.global().inComponents().forEach((component) -> exitArguments.add(source.get(component)));

		if (returnValue != null) {
			exitArguments.add(returnValue);
		}

		exitArguments.add(source.get(layout.thrown()));
		layout.global().components().forEach((component) -> exitArguments.add(source.get(component)));

		emit(unit, source, postconditions, List.of(new Branch(List.of(), summary.exit().apply(exitArguments))));
	}

	/**
	 * call [x,] @thrown := m(a_1 .. a_n), through the summaries of m:
	 *   goal  P_k(s), checks of the arguments, not pre_i(a)            => false   (per precondition)
	 *   rule  P_k(s), ..., pre(a)                                       => entry_m(a, G)
	 *   rule  P_k(s), ..., pre(a), exit_m(a, G, r, th, G')              => P_(k+1)(s[x := r, thr := th, G := G'])
	 */
	private void translateCall(final Unit unit, final CallStmt call, final State source,
			final ValueToChcTranslator values, final FreshVars fresh) {
		final SootMethod callee = call.getInvokeExpr().getMethod();
		final MethodSummary calleeSummary = context.summary(callee);
		final var parts = new ArrayList<Translation>();
		final var arguments = new ArrayList<SmtTerm>();

		for (int i = 0; i < call.getInvokeExpr().getArgCount(); i++) {
			final Translation argument = values.coerce(values.translate(call.getInvokeExpr().getArg(i)),
					calleeSummary.parameterSorts().get(i));
			parts.add(argument);
			arguments.add(argument.term());
		}

		// The callee's preconditions, evaluated on the actual arguments and the current heap, are
		// obligations of the call: each becomes a "precondition of m" goal.
		final ValueToChcTranslator contract = ValueToChcTranslator.forContract(context, arguments, null,
				source.get(layout.heap()), null, fresh);
		parts.add(ContractTranslator.asObligations(ContractTranslator.preconditions(callee), contract,
				"precondition of " + callee.getName()));
		final Translation all = Translation.combine(null, parts);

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

		return layout.method().getDeclaringClass().getShortName() + "." + layout.method().getName() + " #"
				+ layout.indexOf(unit) + ": " + text(unit) + target + line;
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
