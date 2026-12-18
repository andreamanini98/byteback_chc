package byteback.syntax.chc;

import java.util.ArrayList;
import java.util.List;

import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;

/**
 * How the objects of one user class C (created with {@code new C(...)}) are stored on the heap.
 *
 * <pre>
 * Object  ::= ... | O_C_Point (getC_Point : C_Point) | ...
 * C_Point ::= C_Point (Point.x : Int) (Point.y : Int) (Point.next : Addr)
 * </pre>
 *
 * The ADT has one field per instance field of C, including the fields inherited from user
 * superclasses (a heap cell holds the whole object). Field sorts follow ChcTypes: boolean -> Bool,
 * integral types -> Int, references (arrays and objects) -> Addr. Static fields are not part of
 * objects (and are not supported yet).
 *
 * Names are chosen by HeapTypes: ADT "C_" + class name, constructor "O_" + ADT, getter "get" + ADT,
 * selectors "Point.x" for a field declared by the class itself and "B.A.x" for a field x that
 * class B inherits from A. Selectors must be unique across all ADTs (one SMT namespace), and the
 * "C_" prefix and the '.' keep every one of these symbols distinct from locals (see ChcNames).
 *
 * The encoder uses a class kind as follows (h the heap, p the address of an object):
 * <ul>
 * <li>{@code new C}: {@code (heap.alloc h (O_C (C 0 .. false .. null)))}, see {@link #makeDefault};</li>
 * <li>null check of {@code p.f} / {@code p.m()}: {@code (is-O_C (heap.read h p))}, see
 * {@link HeapKind#test};</li>
 * <li>{@code p.f}: {@code (C.f (getC (heap.read h p)))}, see {@link HeapKind#select};</li>
 * <li>{@code p.f = v}: {@code (heap.write h p (O_C (C .. v ..)))}, the object rebuilt with one field
 * replaced, see {@link #update}.</li>
 * </ul>
 *
 * @param constructor the Object constructor, e.g. O_C_Point
 * @param getter      the selector of the constructor, e.g. getC_Point
 * @param adt         the ADT (sort and constructor), e.g. C_Point
 * @param fields      the ADT fields, inherited fields first (as Java lays objects out)
 * @param description the Java class name, printed as a comment in declare-heap
 */
public record HeapClassKind(String constructor, String getter, String adt, List<Field> fields,
		String description) implements HeapKind {

	public HeapClassKind {
		fields = List.copyOf(fields);
	}

	/**
	 * The cell value of a freshly allocated object: every field has Java's default value (0, false,
	 * null). Used by {@code new C}, before the constructor runs.
	 */
	public SmtTerm makeDefault() {
		final var values = new ArrayList<SmtTerm>();

		for (final Field field : fields) {
			values.add(defaultValue(field.sort()));
		}

		return make(values);
	}

	/**
	 * The cell value {@code object} with one field replaced: {@code (O_C (C f1(o) .. v .. fn(o)))}.
	 * The other fields are copied through their selectors. Only meaningful where {@link #test} holds
	 * on {@code object}; the field write is guarded by a "null" obligation.
	 */
	public SmtTerm update(final SmtTerm object, final Field changed, final SmtTerm value) {
		final var values = new ArrayList<SmtTerm>();

		for (final Field field : fields) {
			values.add(field.equals(changed) ? value : select(field, object));
		}

		return make(values);
	}

	/** Java's default value of a field of the given sort: 0, false or null. */
	public static SmtTerm defaultValue(final SmtSort sort) {
		if (sort.equals(SmtSort.BOOL)) {
			return Smt.FALSE;
		}

		if (sort.equals(SmtSort.ADDR)) {
			return Smt.NULL;
		}

		return Smt.ZERO;
	}

}
