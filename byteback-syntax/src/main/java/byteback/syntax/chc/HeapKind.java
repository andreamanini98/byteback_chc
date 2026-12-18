package byteback.syntax.chc;

import java.util.List;

import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;

/**
 * One constructor of the heap's Object sort, i.e. one kind of value that can be stored in a heap
 * cell, together with the SMT symbols that build, recognise and inspect it.
 *
 * Every kind has the same two-layer shape (see HeapDeclaration):
 *
 * <pre>
 * Object ::= O_Empty | O_K (getK : K) | ...       one wrapper constructor per kind
 * K      ::= K (f1 : S1) ... (fn : Sn)            one ADT per kind, with the kind's fields
 * </pre>
 *
 * Two kinds exist (milestone C):
 * <ul>
 * <li>{@link HeapArrayKind}: a Java array type T[]; a single field, the length (the contents are
 * kept outside the heap by the array model);</li>
 * <li>{@link HeapClassKind}: a user class C created with {@code new}; one field per instance field
 * of C and of its user superclasses.</li>
 * </ul>
 */
public sealed interface HeapKind permits HeapArrayKind, HeapClassKind {

	/** A field of the kind's ADT: its selector symbol (globally unique) and its sort. */
	record Field(String selector, SmtSort sort) {
	}

	/** The constructor of Object wrapping the ADT, e.g. O_IntArr; also names the tester is-O_IntArr. */
	String constructor();

	/** The selector of {@link #constructor()}, Object -> ADT, e.g. getIntArr. */
	String getter();

	/** The name of the ADT, used both as its sort and as its only constructor, e.g. IntArr. */
	String adt();

	/** The fields of the ADT, in declaration order. */
	List<Field> fields();

	/** The Java type, printed as a comment in declare-heap. */
	String description();

	/** The sort of the kind's ADT (the sort returned by the getter). */
	default SmtSort adtSort() {
		return SmtSort.named(adt());
	}

	/**
	 * {@code (is-O_K object)}: true iff the cell value was built by this kind's constructor. Reading
	 * the null address or an unallocated one yields O_Empty, so the tester is also the null check.
	 */
	default SmtTerm test(final SmtTerm object) {
		return Smt.tester(constructor(), object);
	}

	/** {@code (O_K (K v1 .. vn))}: the cell value with the given field values, in field order. */
	default SmtTerm make(final List<SmtTerm> values) {
		if (values.size() != fields().size()) {
			throw new ChcTranslationException("Kind " + adt() + " has " + fields().size() + " fields, got "
					+ values.size() + " values");
		}

		return Smt.app(constructor(), SmtSort.OBJECT, Smt.app(adt(), adtSort(), values));
	}

	/**
	 * {@code (f (getK object))}: the value of one field of a cell value. Selectors are total in SMT,
	 * so the result is meaningful only where {@link #test} holds.
	 */
	default SmtTerm select(final Field field, final SmtTerm object) {
		return Smt.app(field.selector(), field.sort(), Smt.app(getter(), adtSort(), object));
	}

}
