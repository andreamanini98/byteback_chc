package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.function.BinaryOperator;

import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.DefineFun;
import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;
import byteback.syntax.scene.type.declaration.member.method.body.Vimp;
import byteback.syntax.scene.type.declaration.member.method.body.value.CallExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.ConditionalExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.HeapRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.ImpliesExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.LogicConstant;
import byteback.syntax.scene.type.declaration.member.method.body.value.ReturnRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.ThrownRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.UnitConstant;
import byteback.syntax.scene.type.declaration.member.method.body.value.analyzer.VimpTypeInterpreter;
import byteback.syntax.scene.type.declaration.member.method.reference.ExternalRef;
import byteback.syntax.scene.type.declaration.member.method.tag.BehaviorTagMarker;
import byteback.syntax.scene.type.declaration.member.method.tag.PreludeTag;
import byteback.syntax.scene.type.declaration.member.method.tag.PreludeTagAccessor;
import soot.BooleanType;
import soot.ByteType;
import soot.CharType;
import soot.IntType;
import soot.Local;
import soot.LongType;
import soot.ShortType;
import soot.SootMethod;
import soot.Type;
import soot.Value;
import soot.jimple.AddExpr;
import soot.jimple.AndExpr;
import soot.jimple.BinopExpr;
import soot.jimple.CastExpr;
import soot.jimple.CmpExpr;
import soot.jimple.DivExpr;
import soot.jimple.EqExpr;
import soot.jimple.GeExpr;
import soot.jimple.GtExpr;
import soot.jimple.IntConstant;
import soot.jimple.LeExpr;
import soot.jimple.LengthExpr;
import soot.jimple.LongConstant;
import soot.jimple.LtExpr;
import soot.jimple.MulExpr;
import soot.jimple.NeExpr;
import soot.jimple.NegExpr;
import soot.jimple.NullConstant;
import soot.jimple.OrExpr;
import soot.jimple.ParameterRef;
import soot.jimple.RemExpr;
import soot.jimple.ShlExpr;
import soot.jimple.ShrExpr;
import soot.jimple.SubExpr;
import soot.jimple.ThisRef;
import soot.jimple.XorExpr;

/**
 * Translates a Vimp value into a {@link Translation}: an SMT term plus the guards and obligations
 * (safety checks) of its evaluation. The checks are produced here, where the expression is
 * translated, so no access position (even inside an assertion) can lose its check.
 *
 * The translator is created for one evaluation context:
 * - a unit of a procedure: values of locals, receiver, parameters, heap, ... come from the source
 *   state;
 * - a contract: receiver/parameters/return value/heap are given explicitly (e.g. the arguments of
 *   a call);
 * - a behavior body (inline mode): locals are the define-fun parameters; no helper variables can
 *   be introduced (there is no clause to quantify them), so array lengths are written inline.
 */
public class ValueToChcTranslator {

	private final ChcContext context;

	private final IntSemantics ints;

	private final StateLayout layout;

	private final State state;

	private final Map<Local, SmtTerm> bound;

	private final SmtTerm receiver;

	private final List<SmtTerm> parameters;

	private final SmtTerm returnValue;

	private final SmtTerm heap;

	private final SmtTerm thrown;

	private final boolean inline;

	private final FreshVars fresh;

	private ValueToChcTranslator(final ChcContext context, final IntSemantics ints, final StateLayout layout,
			final State state, final Map<Local, SmtTerm> bound, final SmtTerm receiver, final List<SmtTerm> parameters,
			final SmtTerm returnValue, final SmtTerm heap, final SmtTerm thrown, final boolean inline,
			final FreshVars fresh) {
		this.context = context;
		this.ints = ints;
		this.layout = layout;
		this.state = state;
		this.bound = bound;
		this.receiver = receiver;
		this.parameters = parameters;
		this.returnValue = returnValue;
		this.heap = heap;
		this.thrown = thrown;
		this.inline = inline;
		this.fresh = fresh;
	}

	/** Values of a procedure unit, evaluated in the given state. */
	public static ValueToChcTranslator forState(final ChcContext context, final StateLayout layout,
			final State state, final FreshVars fresh) {
		final var parameters = layout.parameters().stream().map(state::get).toList();
		final SmtTerm returnValue = layout.hasReturnValue() ? state.get(layout.returnValue()) : null;
		final SmtTerm receiver = layout.hasReceiver() ? state.get(layout.receiver()) : null;

		return new ValueToChcTranslator(context, context.ints(), layout, state, Map.of(), receiver, parameters,
				returnValue, state.get(layout.heap()), state.get(layout.thrown()), false, fresh);
	}

	/**
	 * A specification (contract) of a method, with explicit inputs, return value and heap. The
	 * inputs are in summary order: the receiver first for an instance method (it is "@this" in the
	 * contract), then the parameters.
	 */
	public static ValueToChcTranslator forContract(final ChcContext context, final SootMethod method,
			final List<SmtTerm> inputs, final SmtTerm returnValue, final SmtTerm heap, final SmtTerm thrown,
			final FreshVars fresh) {
		final SmtTerm receiver = method.isStatic() ? null : inputs.get(0);
		final List<SmtTerm> parameters = method.isStatic() ? inputs : inputs.subList(1, inputs.size());

		return new ValueToChcTranslator(context, context.specInts(), null, null, Map.of(), receiver, parameters,
				returnValue, heap, thrown, false, fresh);
	}

	/** The body of a behavior (define-fun): locals are bound to the function parameters. */
	public static ValueToChcTranslator forBehavior(final ChcContext context, final Map<Local, SmtTerm> bound,
			final SmtTerm heap) {
		return new ValueToChcTranslator(context, context.specInts(), null, null, Map.copyOf(bound), null, null, null,
				heap, null, true, new FreshVars());
	}

	/** The same context, with some locals (e.g. quantifier bindings) bound to the given terms. */
	public ValueToChcTranslator withBound(final Map<Local, SmtTerm> extra) {
		final var all = new HashMap<>(bound);
		all.putAll(extra);

		return new ValueToChcTranslator(context, ints, layout, state, all, receiver, parameters, returnValue, heap,
				thrown, inline, fresh);
	}

	// ---------------------------------------------------------------------------------------------
	// Accessors used by the array models
	// ---------------------------------------------------------------------------------------------

	public SmtTerm heap() {
		if (heap == null) {
			throw new ChcTranslationException("No heap in this context");
		}

		return heap;
	}

	public StateLayout layout() {
		if (layout == null) {
			throw new ChcTranslationException("No state layout in this context (specification)");
		}

		return layout;
	}

	public State state() {
		if (state == null) {
			throw new ChcTranslationException("No state in this context (specification)");
		}

		return state;
	}

	public FreshVars fresh() {
		return fresh;
	}

	public boolean inline() {
		return inline;
	}

	// ---------------------------------------------------------------------------------------------
	// Sort coercions: javac encodes booleans as ints in places (e.g. "$z0 == 0")
	// ---------------------------------------------------------------------------------------------

	public static SmtTerm coerce(final SmtTerm term, final SmtSort sort) {
		if (term.sort().equals(sort)) {
			return term;
		}

		if (sort.equals(SmtSort.BOOL) && term.sort().equals(SmtSort.INT)) {
			if (term instanceof final SmtTerm.Lit literal && literal.text().equals("0")) {
				return Smt.FALSE;
			}

			if (term instanceof final SmtTerm.Lit literal && literal.text().equals("1")) {
				return Smt.TRUE;
			}

			return Smt.distinct(term, Smt.ZERO);
		}

		if (sort.equals(SmtSort.INT) && term.sort().equals(SmtSort.BOOL)) {
			if (term.equals(Smt.TRUE)) {
				return Smt.intConst(1);
			}

			if (term.equals(Smt.FALSE)) {
				return Smt.ZERO;
			}

			return Smt.ite(term, Smt.intConst(1), Smt.ZERO);
		}

		throw new ChcTranslationException("Cannot convert " + term.toSmt() + " of sort " + term.sort() + " to " + sort);
	}

	public Translation coerce(final Translation translation, final SmtSort sort) {
		return translation.withTerm(coerce(translation.term(), sort));
	}

	public Translation toInt(final Translation translation) {
		return coerce(translation, SmtSort.INT);
	}

	public Translation toBool(final Translation translation) {
		return coerce(translation, SmtSort.BOOL);
	}

	// ---------------------------------------------------------------------------------------------
	// Translation
	// ---------------------------------------------------------------------------------------------

	/**
	 * The translation of a Vimp value. The case order matters: array reads must be recognised
	 * before the generic CallExpr case (after HeapReadTransformer they are calls to unbox), and
	 * the "@thrown == unit" check before the generic equality.
	 */
	public Translation translate(final Value original) {
		// NestedExpr and AggregateExpr (a NestedExpr) only wrap the real value.
		final Value value = Vimp.v().unnest(original);

		// --- arrays: delegated to the array model ------------------------------------------------
		final Optional<HeapAccess.ArrayRead> read = HeapAccess.asArrayRead(value);

		if (read.isPresent()) {
			return context.arrays().read(read.get().base(), read.get().index(), this);
		}

		if (value instanceof final LengthExpr lengthExpr) {
			return context.arrays().length(lengthExpr.getOp(), this);
		}

		// --- object fields: delegated to the object model (milestone C) ------------------------
		// After HeapReadTransformer a field read is store.read(heap, p, FieldPointer(f)), a CallExpr:
		// it must be recognised before the generic CallExpr case.
		final Optional<HeapAccess.FieldRead> fieldRead = HeapAccess.asFieldRead(value);

		if (fieldRead.isPresent()) {
			if (fieldRead.get().base() == null) {
				throw new ChcTranslationException("Static fields are not supported: " + value);
			}

			return context.objects().readField(fieldRead.get().base(), fieldRead.get().field(), this);
		}

		// --- variables and references: values taken from the context --------------------------
		if (value instanceof final Local local) {
			return Translation.of(local(local));
		}

		if (value instanceof final ParameterRef parameterRef) {
			if (parameters == null) {
				throw new ChcTranslationException("No parameters in this context: " + value);
			}

			return Translation.of(parameters.get(parameterRef.getIndex()));
		}

		if (value instanceof ReturnRef) {
			if (returnValue == null) {
				throw new ChcTranslationException("No return value in this context");
			}

			return Translation.of(returnValue);
		}

		if (value instanceof HeapRef) {
			return Translation.of(heap());
		}

		// @this: the receiver of the instance method (in "assume @this != null" and in contracts).
		if (value instanceof ThisRef) {
			if (receiver == null) {
				throw new ChcTranslationException("No receiver in this context: " + value);
			}

			return Translation.of(receiver);
		}

		// --- constants --------------------------------------------------------------------------
		if (value instanceof final IntConstant constant) {
			return Translation.of(Smt.intConst(constant.value));
		}

		if (value instanceof final LongConstant constant) {
			return Translation.of(Smt.intConst(constant.value));
		}

		if (value instanceof final LogicConstant constant) {
			return Translation.of(Smt.boolConst(constant.getValue()));
		}

		if (value instanceof NullConstant) {
			return Translation.of(Smt.NULL);
		}

		// --- the exception flag: "@thrown == unit" means "no exception" (thr is false) -----------
		if (value instanceof final EqExpr eqExpr && isThrownCheck(eqExpr)) {
			return Translation.of(Smt.not(thrown()));
		}

		if (value instanceof final NeExpr neExpr && isThrownCheck(neExpr)) {
			return Translation.of(thrown());
		}

		// --- integer arithmetic: overflow handling delegated to IntSemantics -------------------
		if (value instanceof final CastExpr castExpr) {
			return cast(castExpr);
		}

		if (value instanceof final AddExpr expr) {
			return arithmetic(expr, ints::add);
		}

		if (value instanceof final SubExpr expr) {
			return arithmetic(expr, ints::sub);
		}

		if (value instanceof final MulExpr expr) {
			return arithmetic(expr, ints::mul);
		}

		if (value instanceof final DivExpr expr) {
			return arithmetic(expr, ints::div);
		}

		if (value instanceof final RemExpr expr) {
			return arithmetic(expr, ints::rem);
		}

		if (value instanceof final ShlExpr expr) {
			return shift(expr, true);
		}

		if (value instanceof final ShrExpr expr) {
			return shift(expr, false);
		}

		// Negation: "not" on booleans, arithmetic negation (which can overflow on MIN) on integers.
		if (value instanceof final NegExpr expr) {
			final Translation operand = translate(expr.getOp());

			if (operand.term().sort().equals(SmtSort.BOOL)) {
				return operand.withTerm(Smt.not(operand.term()));
			}

			final Translation negated = ints.neg(operandType(expr), operand.term());

			return Translation.combine(negated.term(), operand, negated);
		}

		// --- comparisons and boolean connectives -------------------------------------------------
		// lcmp (long comparison): -1, 0 or 1.
		if (value instanceof final CmpExpr expr) {
			return integerBinary(expr, (a, b) -> Smt.ite(Smt.lt(a, b), Smt.intConst(-1),
					Smt.ite(Smt.eq(a, b), Smt.ZERO, Smt.intConst(1))));
		}

		if (value instanceof final EqExpr expr) {
			return equality(expr, false);
		}

		if (value instanceof final NeExpr expr) {
			return equality(expr, true);
		}

		if (value instanceof final LtExpr expr) {
			return integerBinary(expr, Smt::lt);
		}

		if (value instanceof final LeExpr expr) {
			return integerBinary(expr, Smt::le);
		}

		if (value instanceof final GtExpr expr) {
			return integerBinary(expr, Smt::gt);
		}

		if (value instanceof final GeExpr expr) {
			return integerBinary(expr, Smt::ge);
		}

		if (value instanceof final ImpliesExpr expr) {
			return booleanBinary(expr, Smt::implies);
		}

		// & | ^ on booleans (javac does not short-circuit them; && and || are compiled to jumps).
		if (value instanceof final AndExpr expr) {
			return booleanBinary(expr, (a, b) -> Smt.and(a, b));
		}

		if (value instanceof final OrExpr expr) {
			return booleanBinary(expr, (a, b) -> Smt.or(a, b));
		}

		if (value instanceof final XorExpr expr) {
			return booleanBinary(expr, Smt::xor);
		}

		if (value instanceof final ConditionalExpr expr) {
			return conditional(expr);
		}

		// --- calls inside expressions: BBLib operators and behaviors ------------------------------
		if (value instanceof final CallExpr callExpr) {
			return call(callExpr);
		}

		// The support checker should have rejected anything else.
		throw new ChcTranslationException("Unsupported value " + value + " (" + value.getClass().getSimpleName() + ")");
	}

	/** A local: bound variables (behavior parameters, quantifier bindings) first, then the state. */
	private SmtTerm local(final Local local) {
		final SmtTerm boundTerm = bound.get(local);

		if (boundTerm != null) {
			return boundTerm;
		}

		return state().get(layout().local(local));
	}

	private SmtTerm thrown() {
		if (thrown == null) {
			throw new ChcTranslationException("No thrown flag in this context");
		}

		return thrown;
	}

	/** "@thrown == unit" / "@thrown != unit": the only uses of @thrown (Bool flag, true = thrown). */
	static boolean isThrownCheck(final BinopExpr expr) {
		final Value left = Vimp.v().unnest(expr.getOp1());
		final Value right = Vimp.v().unnest(expr.getOp2());

		return (left instanceof ThrownRef && right instanceof UnitConstant)
				|| (left instanceof UnitConstant && right instanceof ThrownRef);
	}

	/** The Java type ByteBack assigns to a value (int-like operands are joined, as in Boogie). */
	private static Type operandType(final Value value) {
		return VimpTypeInterpreter.v().typeOf(value);
	}

	private interface IntOperation {
		Translation apply(Type type, SmtTerm a, SmtTerm b);
	}

	/**
	 * A binary arithmetic operation: operands first (their checks come first, Java evaluates
	 * left to right), then the operation's own checks (division by zero, overflow).
	 */
	private Translation arithmetic(final BinopExpr expr, final IntOperation operation) {
		final Translation left = toInt(translate(expr.getOp1()));
		final Translation right = toInt(translate(expr.getOp2()));
		final Translation result = operation.apply(operandType(expr), left.term(), right.term());

		return Translation.combine(result.term(), left, right, result);
	}

	/**
	 * x << k / x >> k with a constant k, reduced like the JVM (k & 31 for int, k & 63 for long);
	 * shifts by a variable are rejected by the checker (they would be non-linear).
	 */
	private Translation shift(final BinopExpr expr, final boolean left) {
		final Value distance = Vimp.v().unnest(expr.getOp2());

		if (!(distance instanceof final IntConstant constant)) {
			throw new ChcTranslationException("Shift by a non-constant distance: " + expr);
		}

		final Type type = operandType(expr.getOp1());
		final int k = constant.value & (type instanceof LongType ? 63 : 31);
		final Translation operand = toInt(translate(expr.getOp1()));
		final Translation result = left ? ints.shl(type, operand.term(), k) : ints.shr(type, operand.term(), k);

		return Translation.combine(result.term(), operand, result);
	}

	/** A binary operation on two Int operands with no checks of its own (comparisons, lcmp). */
	private Translation integerBinary(final BinopExpr expr, final BinaryOperator<SmtTerm> operator) {
		final Translation left = toInt(translate(expr.getOp1()));
		final Translation right = toInt(translate(expr.getOp2()));

		return Translation.combine(operator.apply(left.term(), right.term()), left, right);
	}

	/** A boolean connective; at least one operand must be Bool (the other may be a 0/1 int). */
	private Translation booleanBinary(final BinopExpr expr, final BinaryOperator<SmtTerm> operator) {
		final Translation left = translate(expr.getOp1());
		final Translation right = translate(expr.getOp2());

		if (!left.term().sort().equals(SmtSort.BOOL) && !right.term().sort().equals(SmtSort.BOOL)) {
			throw new ChcTranslationException("Integer bit operation is not supported: " + expr);
		}

		return Translation.combine(operator.apply(toBool(left).term(), toBool(right).term()), left, right);
	}

	/** == / != on any sort (Int, Bool, Addr); mixed Bool/Int operands are reconciled. */
	private Translation equality(final BinopExpr expr, final boolean negated) {
		final Translation left = translate(expr.getOp1());
		final Translation right = translate(expr.getOp2());
		final SmtTerm term = equalityTerm(left.term(), right.term(), negated);

		return Translation.combine(term, left, right);
	}

	private static SmtTerm equalityTerm(SmtTerm left, SmtTerm right, final boolean negated) {
		if (!left.sort().equals(right.sort())) {
			// Bool compared with an int (javac): compare as booleans if one side is a literal 0/1,
			// otherwise as integers.
			if (left.sort().equals(SmtSort.BOOL)) {
				right = right instanceof SmtTerm.Lit ? coerce(right, SmtSort.BOOL) : right;
				left = right.sort().equals(SmtSort.BOOL) ? left : coerce(left, SmtSort.INT);
			} else {
				left = left instanceof SmtTerm.Lit ? coerce(left, SmtSort.BOOL) : left;
				right = left.sort().equals(SmtSort.BOOL) ? right : coerce(right, SmtSort.INT);
			}
		}

		return negated ? Smt.distinct(left, right) : Smt.eq(left, right);
	}

	/**
	 * (T) x: boolean <-> int conversions become ite / distinct; widening integral casts are the
	 * identity; narrowing ones (e.g. (byte) i, (int) l) are exact wrap-arounds in every mode.
	 * Reference casts check the dynamic type (obligation "cast", see ObjectModel.cast).
	 */
	private Translation cast(final CastExpr castExpr) {
		final Type from = operandType(castExpr.getOp());
		final Type to = castExpr.getCastType();
		final Translation operand = translate(castExpr.getOp());

		if (to instanceof BooleanType) {
			return toBool(operand);
		}

		if (ChcTypes.isReference(to)) {
			return context.objects().cast(operand, from, to, heap());
		}

		if (!ChcTypes.isIntegral(to)) {
			if (to.equals(from)) {
				return operand;
			}

			throw new ChcTranslationException("Unsupported cast " + castExpr);
		}

		final Translation integer = toInt(operand);

		if (from instanceof BooleanType || isWidening(from, to)) {
			return integer;
		}

		return integer.withTerm(ints.narrow(to, integer.term()));
	}

	/** True if every value of type from is a value of type to. */
	private static boolean isWidening(final Type from, final Type to) {
		if (from.equals(to) || to instanceof LongType) {
			return true;
		}

		if (to instanceof IntType) {
			return from instanceof ByteType || from instanceof ShortType || from instanceof CharType;
		}

		if (to instanceof ShortType) {
			return from instanceof ByteType;
		}

		return false;
	}

	/**
	 * if c then a else b. The obligations of a branch only apply when that branch is taken, so
	 * they are written as (=> c o) and (=> (not c) o).
	 */
	private Translation conditional(final ConditionalExpr expr) {
		final Translation condition = toBool(translate(expr.getOp1()));
		final Translation thenValue = translate(expr.getOp2());
		final Translation elseValue = coerce(translate(expr.getOp3()), thenValue.term().sort());
		final SmtTerm c = condition.term();
		Translation result = Translation.combine(Smt.ite(c, thenValue.term(), elseValue.term()), condition);

		for (final SmtTerm guard : thenValue.guards()) {
			result = result.withGuard(guard);
		}

		for (final SmtTerm guard : elseValue.guards()) {
			result = result.withGuard(guard);
		}

		for (final Translation.Obligation obligation : thenValue.obligations()) {
			result = result.withObligation(Smt.implies(c, obligation.condition()), obligation.kind());
		}

		for (final Translation.Obligation obligation : elseValue.obligations()) {
			result = result.withObligation(Smt.implies(Smt.not(c), obligation.condition()), obligation.kind());
		}

		return result;
	}

	/**
	 * A call inside an expression: a BBLib operator (@Prelude, mapped to an SMT operator) or a
	 * behavior (applied to its define-fun; the arguments already include the heap, as ByteBack
	 * passes it). Procedural calls are CallStmt units and handled by UnitToChcTranslator.
	 */
	private Translation call(final CallExpr callExpr) {
		if (callExpr.getMethodRef() instanceof ExternalRef) {
			throw new ChcTranslationException("Unsupported ByteBack helper " + callExpr.getMethodRef().getName());
		}

		final SootMethod method = callExpr.getMethod();
		final var arguments = new ArrayList<Translation>();

		for (final Value argument : callExpr.getArgs()) {
			arguments.add(translate(argument));
		}

		final Optional<PreludeTag> prelude = PreludeTagAccessor.v().get(method);

		if (prelude.isPresent()) {
			final List<SmtTerm> terms = arguments.stream().map(Translation::term).toList();

			return Translation.combine(prelude(prelude.get().getDefinitionSymbol(), terms), arguments);
		}

		if (BehaviorTagMarker.v().hasTag(method)) {
			final DefineFun function = context.behavior(method);

			if (function.parameters().size() != arguments.size()) {
				throw new ChcTranslationException("Behavior " + function.name() + " expects "
						+ function.parameters().size() + " arguments, got " + arguments.size());
			}

			final var terms = new ArrayList<SmtTerm>();

			for (int i = 0; i < arguments.size(); i++) {
				terms.add(coerce(arguments.get(i).term(), function.parameters().get(i).sort()));
			}

			return Translation.combine(Smt.app(function.name(), function.sort(), terms), arguments);
		}

		throw new ChcTranslationException("Call to a method that is neither a behavior nor a prelude operator: "
				+ method.getSignature());
	}

	/** BBLib operators (byteback.specification.Operators), see ByteBackPrelude.bpl. */
	private static SmtTerm prelude(final String symbol, final List<SmtTerm> arguments) {
		return switch (symbol) {
			case "eq" -> equalityTerm(arguments.get(0), arguments.get(1), false);
			case "neq" -> equalityTerm(arguments.get(0), arguments.get(1), true);
			case "int.lt" -> Smt.lt(coerce(arguments.get(0), SmtSort.INT), coerce(arguments.get(1), SmtSort.INT));
			case "int.lte" -> Smt.le(coerce(arguments.get(0), SmtSort.INT), coerce(arguments.get(1), SmtSort.INT));
			case "int.gt" -> Smt.gt(coerce(arguments.get(0), SmtSort.INT), coerce(arguments.get(1), SmtSort.INT));
			case "int.gte" -> Smt.ge(coerce(arguments.get(0), SmtSort.INT), coerce(arguments.get(1), SmtSort.INT));
			case "and" -> Smt.and(arguments.stream().map((a) -> coerce(a, SmtSort.BOOL)).toList());
			case "or" -> Smt.or(arguments.stream().map((a) -> coerce(a, SmtSort.BOOL)).toList());
			case "not" -> Smt.not(coerce(arguments.get(0), SmtSort.BOOL));
			case "implies" -> Smt.implies(coerce(arguments.get(0), SmtSort.BOOL), coerce(arguments.get(1), SmtSort.BOOL));
			case "iff" -> Smt.eq(coerce(arguments.get(0), SmtSort.BOOL), coerce(arguments.get(1), SmtSort.BOOL));
			default -> throw new ChcTranslationException("Unsupported prelude operator " + symbol);
		};
	}

}
