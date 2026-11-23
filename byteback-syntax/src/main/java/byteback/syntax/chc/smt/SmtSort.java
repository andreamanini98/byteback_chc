package byteback.syntax.chc.smt;

/**
 * Sort of an SMT term: Bool, Int, a named sort (Heap, Addr, Object, heap ADTs) or an SMT array.
 *
 * Sorts are immutable records, so they can be compared with {@code equals} (used by
 * {@link byteback.syntax.chc.ChcPredicate#apply} to catch wrongly ordered arguments).
 *
 * Mapping of Java types (see ChcTypes): boolean -> BOOL; byte, short, char, int, long -> INT;
 * any array reference -> ADDR (the array object lives on the heap); the contents of an array
 * local (split model) -> (Array Int Int) or (Array Int Bool).
 *
 * @param kind    which of the four shapes this sort has
 * @param name    the printed name (BOOL, INT, NAMED); null for arrays
 * @param index   the index sort (ARRAY only)
 * @param element the element sort (ARRAY only)
 */
public record SmtSort(Kind kind, String name, SmtSort index, SmtSort element) {

	public enum Kind {
		/** The SMT-LIB Bool sort. */
		BOOL,
		/** The SMT-LIB Int sort (mathematical integers). */
		INT,
		/** A sort declared elsewhere: Heap, Addr, Range, Object (declare-heap) or a heap ADT. */
		NAMED,
		/** (Array index element) from the SMT-LIB theory of arrays. */
		ARRAY
	}

	public static final SmtSort BOOL = new SmtSort(Kind.BOOL, "Bool", null, null);

	public static final SmtSort INT = new SmtSort(Kind.INT, "Int", null, null);

	/** Sorts introduced by {@code declare-heap}. */
	public static final SmtSort HEAP = named("Heap");

	public static final SmtSort ADDR = named("Addr");

	public static final SmtSort OBJECT = named("Object");

	/** A sort declared by name, e.g. named("IntArr") for the ADT of int[] heap objects. */
	public static SmtSort named(final String name) {
		return new SmtSort(Kind.NAMED, name, null, null);
	}

	/** (Array index element), e.g. array(INT, INT) for the contents of an int[] local. */
	public static SmtSort array(final SmtSort index, final SmtSort element) {
		return new SmtSort(Kind.ARRAY, null, index, element);
	}

	public boolean isArray() {
		return kind == Kind.ARRAY;
	}

	/** The SMT-LIB text of the sort, e.g. "Int" or "(Array Int Bool)". */
	public String toSmt() {
		return kind == Kind.ARRAY
				? "(Array " + index.toSmt() + " " + element.toSmt() + ")"
				: name;
	}

	@Override
	public String toString() {
		return toSmt();
	}

}
