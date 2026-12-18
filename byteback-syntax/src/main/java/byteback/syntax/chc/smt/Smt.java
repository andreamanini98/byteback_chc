package byteback.syntax.chc.smt;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;

/**
 * Factory of SMT terms. This is the only place where SMT-LIB and heap-theory operator names
 * (Eldarica v2.3 dialect) are written, so a change of dialect is local to this class.
 *
 * The sort of every application is fixed here (there is no type inference): e.g. lt() always
 * builds a Bool term, select() takes the element sort of its array argument. The boolean
 * connectives simplify trivially (true/false absorption, flattening of nested and/or, double
 * negation), which keeps the printed clauses close to hand-written ones.
 */
public final class Smt {

	public static final SmtTerm TRUE = new SmtTerm.Lit("true", SmtSort.BOOL);

	public static final SmtTerm FALSE = new SmtTerm.Lit("false", SmtSort.BOOL);

	public static final SmtTerm ZERO = intConst(0);

	/** The null address of the heap theory. */
	public static final SmtTerm NULL = new SmtTerm.Lit("(as heap.null Addr)", SmtSort.ADDR);

	private Smt() {
	}

	/** An integer literal (Java int and long constants). */
	public static SmtTerm intConst(final long value) {
		return intConst(BigInteger.valueOf(value));
	}

	/** Negative values are written as (- n); built from the BigInteger, so Long.MIN_VALUE is safe. */
	public static SmtTerm intConst(final BigInteger value) {
		if (value.signum() >= 0) {
			return new SmtTerm.Lit(value.toString(), SmtSort.INT);
		}

		return app("-", SmtSort.INT, new SmtTerm.Lit(value.negate().toString(), SmtSort.INT));
	}

	public static SmtTerm boolConst(final boolean value) {
		return value ? TRUE : FALSE;
	}

	/**
	 * Application of an arbitrary symbol with the given result sort. Used by the other factory
	 * methods and for generated symbols (behaviors, java_div, heap ADT constructors/selectors).
	 */
	public static SmtTerm app(final String head, final SmtSort sort, final SmtTerm... args) {
		return new SmtTerm.App(head, sort, List.of(args));
	}

	public static SmtTerm app(final String head, final SmtSort sort, final List<SmtTerm> args) {
		return new SmtTerm.App(head, sort, args);
	}

	// ---------------------------------------------------------------------------------------------
	// Boolean connectives (flattened and trivially simplified)
	// ---------------------------------------------------------------------------------------------

	/**
	 * Conjunction: drops "true", returns "false" if any conjunct is false, inlines nested "and"s.
	 * The empty conjunction is "true"; a single conjunct is returned unchanged.
	 */
	public static SmtTerm and(final List<SmtTerm> terms) {
		final var flat = new ArrayList<SmtTerm>();

		for (final SmtTerm term : terms) {
			if (term.equals(TRUE)) {
				continue;
			}

			if (term.equals(FALSE)) {
				return FALSE;
			}

			if (term instanceof final SmtTerm.App app && app.head().equals("and")) {
				flat.addAll(app.args());
			} else {
				flat.add(term);
			}
		}

		if (flat.isEmpty()) {
			return TRUE;
		}

		if (flat.size() == 1) {
			return flat.get(0);
		}

		return new SmtTerm.App("and", SmtSort.BOOL, flat);
	}

	public static SmtTerm and(final SmtTerm... terms) {
		return and(List.of(terms));
	}

	/** Disjunction, simplified like {@link #and(List)} (dual: "false" is dropped, "true" absorbs). */
	public static SmtTerm or(final List<SmtTerm> terms) {
		final var flat = new ArrayList<SmtTerm>();

		for (final SmtTerm term : terms) {
			if (term.equals(FALSE)) {
				continue;
			}

			if (term.equals(TRUE)) {
				return TRUE;
			}

			if (term instanceof final SmtTerm.App app && app.head().equals("or")) {
				flat.addAll(app.args());
			} else {
				flat.add(term);
			}
		}

		if (flat.isEmpty()) {
			return FALSE;
		}

		if (flat.size() == 1) {
			return flat.get(0);
		}

		return new SmtTerm.App("or", SmtSort.BOOL, flat);
	}

	public static SmtTerm or(final SmtTerm... terms) {
		return or(List.of(terms));
	}

	/** Negation; (not (not x)) is simplified to x, so negated goals stay readable. */
	public static SmtTerm not(final SmtTerm term) {
		if (term.equals(TRUE)) {
			return FALSE;
		}

		if (term.equals(FALSE)) {
			return TRUE;
		}

		if (term instanceof final SmtTerm.App app && app.head().equals("not")) {
			return app.args().get(0);
		}

		return app("not", SmtSort.BOOL, term);
	}

	/** a => b, with the trivial cases (a = true, a = false, b = true) simplified. */
	public static SmtTerm implies(final SmtTerm a, final SmtTerm b) {
		if (a.equals(TRUE)) {
			return b;
		}

		if (a.equals(FALSE) || b.equals(TRUE)) {
			return TRUE;
		}

		return app("=>", SmtSort.BOOL, a, b);
	}

	public static SmtTerm xor(final SmtTerm a, final SmtTerm b) {
		return app("xor", SmtSort.BOOL, a, b);
	}

	public static SmtTerm eq(final SmtTerm a, final SmtTerm b) {
		return app("=", SmtSort.BOOL, a, b);
	}

	public static SmtTerm distinct(final SmtTerm a, final SmtTerm b) {
		return app("distinct", SmtSort.BOOL, a, b);
	}

	/** (ite c a b); the sort is the sort of a (both branches must have the same sort). */
	public static SmtTerm ite(final SmtTerm condition, final SmtTerm a, final SmtTerm b) {
		return app("ite", a.sort(), condition, a, b);
	}

	// ---------------------------------------------------------------------------------------------
	// Integer arithmetic
	// ---------------------------------------------------------------------------------------------

	public static SmtTerm add(final SmtTerm a, final SmtTerm b) {
		return app("+", SmtSort.INT, a, b);
	}

	public static SmtTerm sub(final SmtTerm a, final SmtTerm b) {
		return app("-", SmtSort.INT, a, b);
	}

	public static SmtTerm mul(final SmtTerm a, final SmtTerm b) {
		return app("*", SmtSort.INT, a, b);
	}

	public static SmtTerm neg(final SmtTerm a) {
		return app("-", SmtSort.INT, a);
	}

	/** SMT-LIB integer division (Euclidean; differs from Java for negative operands). */
	public static SmtTerm div(final SmtTerm a, final SmtTerm b) {
		return app("div", SmtSort.INT, a, b);
	}

	/** SMT-LIB modulus (always non-negative; differs from Java's %). */
	public static SmtTerm mod(final SmtTerm a, final SmtTerm b) {
		return app("mod", SmtSort.INT, a, b);
	}

	public static SmtTerm lt(final SmtTerm a, final SmtTerm b) {
		return app("<", SmtSort.BOOL, a, b);
	}

	public static SmtTerm le(final SmtTerm a, final SmtTerm b) {
		return app("<=", SmtSort.BOOL, a, b);
	}

	public static SmtTerm gt(final SmtTerm a, final SmtTerm b) {
		return app(">", SmtSort.BOOL, a, b);
	}

	public static SmtTerm ge(final SmtTerm a, final SmtTerm b) {
		return app(">=", SmtSort.BOOL, a, b);
	}

	// ---------------------------------------------------------------------------------------------
	// SMT arrays
	// ---------------------------------------------------------------------------------------------

	/** (select a i): the element of an SMT array (used for a[i] in the split model). */
	public static SmtTerm select(final SmtTerm array, final SmtTerm index) {
		return app("select", array.sort().element(), array, index);
	}

	/** (store a i v): the array a with element i replaced by v (used for a[i] = v). */
	public static SmtTerm store(final SmtTerm array, final SmtTerm index, final SmtTerm value) {
		return app("store", array.sort(), array, index, value);
	}

	/** ((as const (Array I E)) value) */
	public static SmtTerm constArray(final SmtSort index, final SmtTerm value) {
		final SmtSort sort = SmtSort.array(index, value.sort());

		return app("(as const " + sort.toSmt() + ")", sort, value);
	}

	// ---------------------------------------------------------------------------------------------
	// Heap theory (Esen & Ruemmer, SMT 2022), Eldarica v2.3 names
	// ---------------------------------------------------------------------------------------------

	/** The sort of the (heap, address) pair returned by heap.alloc; never printed. */
	private static final SmtSort HEAP_ADDR_PAIR = SmtSort.named("HeapAddrPair");

	/**
	 * (heap.alloc h o): allocates o on h and returns the pair (new heap, new address). The same
	 * alloc term is used twice (for _1 and _2): alloc is deterministic, so both occurrences denote
	 * the same allocation (as in the reference encoding).
	 */
	public static SmtTerm alloc(final SmtTerm heap, final SmtTerm object) {
		return app("heap.alloc", HEAP_ADDR_PAIR, heap, object);
	}

	/** The heap after an allocation: (heap.heapAddrPair_1 pair). */
	public static SmtTerm allocHeap(final SmtTerm pair) {
		return app("heap.heapAddrPair_1", SmtSort.HEAP, pair);
	}

	/** The address of the allocated object: (heap.heapAddrPair_2 pair). */
	public static SmtTerm allocAddr(final SmtTerm pair) {
		return app("heap.heapAddrPair_2", SmtSort.ADDR, pair);
	}

	/**
	 * (heap.read h a): the object at address a; O_Empty if a is null or not allocated, so a
	 * tester such as (is-O_IntArr (heap.read h a)) is the "non-null array of this type" check.
	 */
	public static SmtTerm read(final SmtTerm heap, final SmtTerm address) {
		return app("heap.read", SmtSort.OBJECT, heap, address);
	}

	/**
	 * (heap.write h a o): the heap h with the object at the allocated address a replaced by o (h
	 * itself if a is not allocated). Used for field writes; the cell keeps its kind.
	 */
	public static SmtTerm write(final SmtTerm heap, final SmtTerm address, final SmtTerm object) {
		return app("heap.write", SmtSort.HEAP, heap, address, object);
	}

	/** (is-C t): true iff the ADT value t was built with constructor C. */
	public static SmtTerm tester(final String constructor, final SmtTerm term) {
		return app("is-" + constructor, SmtSort.BOOL, term);
	}

}
