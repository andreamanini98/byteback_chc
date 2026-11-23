package byteback.syntax.scene.encoder.to_chc;

import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.HeapArrayKind;
import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;
import byteback.syntax.scene.type.declaration.member.method.body.Vimp;
import soot.ArrayType;
import soot.BooleanType;
import soot.Local;
import soot.Type;
import soot.Value;
import soot.jimple.ArrayRef;
import soot.jimple.NewArrayExpr;
import soot.jimple.NullConstant;

/**
 * The split array model of example/ByteBackExampleEncoding.smt2:
 *
 * - on the heap: the array object, i.e. its address, type and length (O_IntArr (IntArr n));
 * - off the heap: the contents of each array local, an (Array Int Int) state component "a!e".
 *
 * Reads and writes are select/store on the contents component; the heap is only changed by
 * allocations. Sound only if an array can be reached through a single local, which
 * OwnershipAnalysis guarantees before this model is chosen.
 */
public class SplitArrayModel implements ArrayModel {

	private final ArrayTypes types;

	public SplitArrayModel(final ArrayTypes types) {
		this.types = types;
	}

	@Override
	public String description() {
		return "split (contents of each array local are a separate SMT array; no aliasing possible)";
	}

	/**
	 * "a!e" of sort (Array Int Int) / (Array Int Bool) for a local a of type T[] with T scalar.
	 * Arrays of other element types (e.g. String[] args) have no contents component: their
	 * elements cannot be accessed (rejected by the checker), only their length.
	 */
	@Override
	public StateComponent contentsComponent(final Local local, final String rawName) {
		if (!ChcTypes.isScalarArray(local.getType())) {
			return null;
		}

		final Type element = ((ArrayType) local.getType()).getElementType();

		return new StateComponent(ChcNames.local(rawName + "!e"), SmtSort.array(SmtSort.INT, ChcTypes.sortOf(element)),
				StateComponent.Kind.LOCAL_CONTENTS, local);
	}

	/**
	 * The heap part of an access to the array at {@code address}: the null/type obligation and its
	 * length. Outside define-funs the length is a helper variable n bound by the guard
	 *   (=> (is-O_T (heap.read h a)) (= (heap.read h a) (O_T (T n))))
	 * The guard is an implication so that it can be assumed in the "null" goal as well (where the
	 * plain equality of the reference would be false and make the goal unreachable); once the
	 * tester holds, it is the reference's equality.
	 */
	private Translation shape(final Type type, final Translation address, final ValueToChcTranslator translator) {
		final HeapArrayKind kind = types.kindOf(type);
		final SmtTerm object = Smt.read(translator.heap(), address.term());

		if (translator.inline()) {
			return Translation.combine(kind.length(object), address).withObligation(kind.test(object), "null");
		}

		final SmtTerm length = translator.fresh().var("n", SmtSort.INT);

		return Translation.combine(length, address)
				.withGuard(Smt.implies(kind.test(object), Smt.eq(object, kind.make(length))))
				.withObligation(kind.test(object), "null");
	}

	/** Adds the obligation 0 <= i < n, where n is the length produced by shape(). */
	private static Translation bounds(final Translation shape, final Translation index) {
		final SmtTerm i = index.term();

		return Translation.combine(i, shape)
				.withObligation(Smt.and(Smt.le(Smt.ZERO, i), Smt.lt(i, shape.term())), "bounds");
	}

	/** The local an array access goes through (in Vimp the base of an access is always a local). */
	private Local baseLocal(final Value base) {
		if (Vimp.v().unnest(base) instanceof final Local local) {
			return local;
		}

		throw new ChcTranslationException("Array base is not a local: " + base);
	}

	private StateComponent contents(final Local local, final ValueToChcTranslator translator) {
		final StateComponent component = translator.layout().contents(local);

		if (component == null) {
			throw new ChcTranslationException("Array local " + local + " has no contents component");
		}

		return component;
	}

	/** lengthof a  ->  %n with guard (=> (is-O_T (heap.read h a)) (= (heap.read h a) (O_T (T %n)))) */
	@Override
	public Translation length(final Value base, final ValueToChcTranslator translator) {
		final Value unnested = Vimp.v().unnest(base);

		return shape(unnested.getType(), translator.translate(unnested), translator);
	}

	/**
	 * a[i]  ->  (select a!e i), with obligations "null" and "bounds". Evaluation order as in Java:
	 * the array and the index are evaluated first, then the JVM checks null, then bounds.
	 */
	@Override
	public Translation read(final Value base, final Value index, final ValueToChcTranslator translator) {
		final Local local = baseLocal(base);
		final Translation address = translator.translate(local);
		final Translation indexTranslation = translator.toInt(translator.translate(index));
		final Translation shape = shape(local.getType(), Translation.of(address.term()), translator);
		final Translation checked = bounds(shape, indexTranslation);
		final SmtTerm element = Smt.select(translator.state().get(contents(local, translator)), indexTranslation.term());

		return Translation.combine(element, address, indexTranslation, checked);
	}

	/**
	 * a[i] = v  ->  a!e := (store a!e i v); the heap is unchanged (only the contents change, and
	 * they are off the heap). Checks: those of i and v, then null, then bounds (JVM order).
	 */
	@Override
	public Effect write(final ArrayRef target, final Value value, final State state,
			final ValueToChcTranslator translator) {
		final Local local = baseLocal(target.getBase());
		final StateComponent contents = contents(local, translator);
		final Translation address = translator.translate(local);
		final Translation index = translator.toInt(translator.translate(target.getIndex()));
		final Translation element = translator.coerce(translator.translate(value), contents.sort().element());
		final Translation shape = shape(local.getType(), Translation.of(address.term()), translator);
		final Translation checked = bounds(shape, index);
		final Translation all = Translation.combine(element.term(), address, index, element, checked);
		final SmtTerm stored = Smt.store(state.get(contents), index.term(), element.term());

		return new Effect(all, state.with(contents, stored));
	}

	/**
	 * x = newarray (T)[n]  ->  obligation n >= 0 ("negsize"), then
	 *   %h := (heap.heapAddrPair_1 (heap.alloc %h (O_T (T n))))
	 *   x  := (heap.heapAddrPair_2 (heap.alloc %h (O_T (T n))))
	 *   x!e := ((as const (Array Int E)) 0 / false)        (Java's default values)
	 */
	@Override
	public Effect allocate(final Local target, final NewArrayExpr expression, final State state,
			final ValueToChcTranslator translator) {
		final Translation size = translator.toInt(translator.translate(expression.getSize()));
		final Translation checked = size.withObligation(Smt.ge(size.term(), Smt.ZERO), "negsize");
		final HeapArrayKind kind = types.kindOf(expression.getType());
		final SmtTerm heap = state.get(translator.layout().heap());
		final SmtTerm pair = Smt.alloc(heap, kind.make(size.term()));
		State result = state.with(translator.layout().heap(), Smt.allocHeap(pair))
				.with(translator.layout().local(target), Smt.allocAddr(pair));
		final StateComponent contents = translator.layout().contents(target);

		if (contents != null) {
			final Type element = ((ArrayType) expression.getType()).getElementType();
			final SmtTerm initial = element instanceof BooleanType ? Smt.FALSE : Smt.ZERO;
			result = result.with(contents, Smt.constArray(SmtSort.INT, initial));
		}

		return new Effect(checked, result);
	}

	/**
	 * x = y (array locals): the address and the contents are copied. Correct only because
	 * OwnershipAnalysis guarantees y is dead afterwards (a move), so the two copies can never
	 * diverge. x = null: only the address changes.
	 */
	@Override
	public State copy(final Local target, final Value source, final State state,
			final ValueToChcTranslator translator) {
		final Value unnested = Vimp.v().unnest(source);
		final StateComponent targetComponent = translator.layout().local(target);

		if (unnested instanceof NullConstant) {
			return state.with(targetComponent, Smt.NULL);
		}

		final Local sourceLocal = baseLocal(unnested);
		State result = state.with(targetComponent, state.get(translator.layout().local(sourceLocal)));
		final StateComponent targetContents = translator.layout().contents(target);
		final StateComponent sourceContents = translator.layout().contents(sourceLocal);

		if (targetContents != null && sourceContents != null) {
			result = result.with(targetContents, state.get(sourceContents));
		}

		return result;
	}

}
