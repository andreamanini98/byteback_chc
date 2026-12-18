package byteback.syntax.scene.encoder.to_chc;

import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.HeapArrayKind;
import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;
import byteback.syntax.scene.type.declaration.member.method.body.Vimp;
import soot.Local;
import soot.Type;
import soot.Value;

/**
 * The part of an array access that is the same in every array model: the array object lives on
 * the heap as (O_T (T length)), so the null check, the length and the bounds check only look at
 * the heap. Subclasses decide where the contents are.
 */
public abstract class AbstractArrayModel implements ArrayModel {

	protected final HeapTypes types;

	protected AbstractArrayModel(final HeapTypes types) {
		this.types = types;
	}

	/** lengthof a  ->  %n with guard (=> (is-O_T (heap.read h a)) (= (heap.read h a) (O_T (T %n)))) */
	@Override
	public Translation length(final Value base, final ValueToChcTranslator translator) {
		final Value unnested = Vimp.v().unnest(base);

		return shape(HeapAccess.staticType(unnested), translator.translate(unnested), translator);
	}

	/**
	 * The heap part of an access to the array at {@code address}: the null/type obligation and its
	 * length. Outside define-funs the length is a helper variable n bound by the guard
	 *   (=> (is-O_T (heap.read h a)) (= (heap.read h a) (O_T (T n))))
	 * The guard is an implication so that it can be assumed in the "null" goal as well (where the
	 * plain equality of the reference would be false and make the goal unreachable); once the
	 * tester holds, it is the reference's equality. In define-funs (inline mode) no helper variable
	 * can be introduced, so the length is the selector term (len (getT (heap.read h a))).
	 */
	protected Translation shape(final Type type, final Translation address, final ValueToChcTranslator translator) {
		final HeapArrayKind kind = types.arrayKind(type);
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
	protected static Translation bounds(final Translation shape, final Translation index) {
		final SmtTerm i = index.term();

		return Translation.combine(i, shape)
				.withObligation(Smt.and(Smt.le(Smt.ZERO, i), Smt.lt(i, shape.term())), "bounds");
	}

	/** The local an array access goes through (in Vimp the base of an access is always a local). */
	protected static Local baseLocal(final Value base) {
		if (Vimp.v().unnest(base) instanceof final Local local) {
			return local;
		}

		throw new ChcTranslationException("Array base is not a local: " + base);
	}

}
