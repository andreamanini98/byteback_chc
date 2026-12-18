package byteback.syntax.scene.encoder.to_chc;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import byteback.syntax.chc.ChcClause;
import byteback.syntax.chc.ChcPredicate;
import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;
import soot.ArrayType;
import soot.Local;
import soot.Type;
import soot.Unit;

/**
 * Java's multianewarray (plan step 13): {@code x = newmultiarray (T)[d1]..[dj]} allocates a
 * distinct array at every level, e.g. new int[2][3] allocates one int[][] of length 2 and two
 * distinct int[] of length 3 stored in its rows. When fewer sizes than dimensions are given (new
 * int[3][]), the last allocated level keeps null rows. Allocating every sub-array explicitly is
 * the faithful semantics (JayHorn answered wrongly in both directions on this construct, see
 * DISCOVERIES.txt). Only the map array model supports it: rows are stored in %MR.
 *
 * The sizes have already been checked ("negsize" goals) by UnitToChcTranslator; the clauses built
 * here assume they hold. Two encodings:
 *
 * Case A - the sizes of all levels with children (d1 .. d(j-1)) are constants and at most
 * MAX_UNROLL arrays are allocated: everything happens in the rule of the unit itself, as a chain
 * of fresh variables (one heap and one address per allocation):
 * <pre>
 *   (= %h1 (heap.heapAddrPair_1 (heap.alloc %h  (O_Arr_int_1 (Arr_int_1 2)))))   outer
 *   (= %a2 (heap.heapAddrPair_2 (heap.alloc %h  ...)))
 *   (= %h3 (heap.heapAddrPair_1 (heap.alloc %h1 (O_IntArr (IntArr 3)))))         row 0
 *   ...
 *   %MI := (store (store %MI %a4 zeros) %a6 zeros)        rows' contents
 *   %MR := (store %MR %a2 (store (store nulls 0 %a4) 1 %a6))
 * </pre>
 * The size of the last level (d_j) may be symbolic: it is only a length.
 *
 * Case B - otherwise (a symbolic size at a level with children, or too many arrays): an allocation
 * loop, the loop a programmer would write, with one extra predicate per level with children,
 * named "<method>@<k>.alloc<l>". Its arguments are the method state, the sizes d, the addresses
 * a_0..a_l of the arrays being filled and their next row indices c_0..c_l:
 * <pre>
 *   start   P_k(s), d >= 0, a_0 allocated (rows null)              => alloc0(s', d, a_0, 0)
 *   fill    alloc_l(s, d, a, c), c_l < d_l, child allocated
 *             leaf child:  row c_l of a_l := child                 => alloc_l(s', d, a, c_l + 1)
 *             inner child: (rows null)                             => alloc_(l+1)(s', d, a a_(l+1), c 0)
 *   done    alloc_l(s, d, a, c), c_l >= d_l
 *             l = 0:  x := a_0                                     => P_(k+1)(s[x := a_0])
 *             l > 0:  row c_(l-1) of a_(l-1) := a_l                => alloc_(l-1)(s', d, a, c_(l-1) + 1)
 * </pre>
 */
public class MultiArrayAllocator {

	/** Case A is used up to this number of allocated arrays (avoids clauses with huge bodies). */
	public static final int MAX_UNROLL = 64;

	/** The first step of the allocation: guards to add to the unit's rule, and its head. */
	public record Start(List<SmtTerm> guards, SmtTerm head) {
	}

	private final ChcContext context;

	private final StateLayout layout;

	private final MapArrayModel map;

	private final int unitIndex;

	private final String comment;

	public MultiArrayAllocator(final ChcContext context, final StateLayout layout, final MapArrayModel map,
			final int unitIndex, final String comment) {
		this.context = context;
		this.layout = layout;
		this.map = map;
		this.unitIndex = unitIndex;
		this.comment = comment;
	}

	/**
	 * Allocates x = new T[d1]..[dj] (type is the full array type, sizes the j given sizes) from the
	 * source state, continuing at the successor unit. Returns the guards and head of the unit's
	 * rule; in Case B the loop clauses are added to the system here.
	 */
	public Start allocate(final Local target, final ArrayType type, final List<SmtTerm> sizes, final State source,
			final Unit successor, final FreshVars fresh) {
		final long count = unrolledCount(sizes);

		if (count >= 0 && count <= MAX_UNROLL) {
			return unrolled(target, type, sizes, source, successor, fresh);
		}

		return loop(target, type, sizes, source, successor, fresh);
	}

	// ---------------------------------------------------------------------------------------------
	// Case A: constant sizes, one clause
	// ---------------------------------------------------------------------------------------------

	/**
	 * Number of arrays Case A would allocate (1 + d1 + d1*d2 + ... up to the last given level), or
	 * -1 if a size of a level with children is not a constant.
	 */
	private static long unrolledCount(final List<SmtTerm> sizes) {
		long total = 1;
		long level = 1;

		for (int i = 0; i < sizes.size() - 1; i++) {
			final Long size = constant(sizes.get(i));

			if (size == null) {
				return -1;
			}

			level = level * Math.max(0, size);
			total += level;

			if (total > MAX_UNROLL) {
				return total;
			}
		}

		return total;
	}

	/** The value of an integer literal term, or null if the term is not a literal. */
	private static Long constant(final SmtTerm term) {
		if (term instanceof final SmtTerm.Lit literal && literal.sort().equals(SmtSort.INT)) {
			return new BigInteger(literal.text()).longValue();
		}

		if (term instanceof final SmtTerm.App app && app.head().equals("-") && app.args().size() == 1
				&& app.args().get(0) instanceof final SmtTerm.Lit literal) {
			return -new BigInteger(literal.text()).longValue();
		}

		return null;
	}

	/** The heap and the contents maps while the allocations are being chained (Case A). */
	private final class Chain {

		SmtTerm heap;

		final Map<StateComponent, SmtTerm> maps = new HashMap<>();

		final List<SmtTerm> guards = new ArrayList<>();

		final FreshVars fresh;

		Chain(final State source, final FreshVars fresh) {
			this.heap = source.get(layout.heap());
			this.fresh = fresh;

			for (final StateComponent component : map.globalComponents()) {
				maps.put(component, source.get(component));
			}
		}

		/** Allocates one array of the type and length; returns its address. */
		SmtTerm allocate(final ArrayType type, final SmtTerm length) {
			final MapArrayModel.Allocation allocation = map.allocateArray(heap, type, length, fresh);
			heap = allocation.heap();
			guards.addAll(allocation.guards());

			return allocation.address();
		}

		/** M := (store M address contents) for the map of arrays of this type. */
		void setContents(final ArrayType type, final SmtTerm address, final SmtTerm contents) {
			final StateComponent component = map.mapFor(type);
			maps.put(component, Smt.store(maps.get(component), address, contents));
		}

		State applyTo(final State state) {
			State result = state.with(layout.heap(), heap);

			for (final Map.Entry<StateComponent, SmtTerm> entry : maps.entrySet()) {
				result = result.with(entry.getKey(), entry.getValue());
			}

			return result;
		}

	}

	private Start unrolled(final Local target, final ArrayType type, final List<SmtTerm> sizes, final State source,
			final Unit successor, final FreshVars fresh) {
		final var chain = new Chain(source, fresh);
		final SmtTerm root = allocateLevel(chain, type, sizes, 0);
		final State result = chain.applyTo(source).with(layout.local(target), root);

		return new Start(chain.guards, result.applyTo(layout.predicateOf(successor)));
	}

	/**
	 * Allocates the array of the given level and, unless it is the last given level, its children
	 * (recursively); the rows of the array are then set to the children's addresses. The array of
	 * the last given level gets default contents (0 / false / null rows, as in new int[3][]).
	 */
	private SmtTerm allocateLevel(final Chain chain, final ArrayType type, final List<SmtTerm> sizes,
			final int level) {
		final SmtTerm length = sizes.get(level);
		final SmtTerm address = chain.allocate(type, length);

		if (level == sizes.size() - 1) {
			if (map.hasMap(type)) {
				chain.setContents(type, address, map.defaultContents(type));
			}

			return address;
		}

		final long count = Math.max(0, constant(length));
		SmtTerm rows = map.defaultContents(type);

		for (long row = 0; row < count; row++) {
			final SmtTerm child = allocateLevel(chain, (ArrayType) type.getElementType(), sizes, level + 1);
			rows = Smt.store(rows, Smt.intConst(row), child);
		}

		chain.setContents(type, address, rows);

		return address;
	}

	// ---------------------------------------------------------------------------------------------
	// Case B: allocation loop
	// ---------------------------------------------------------------------------------------------

	private Start loop(final Local target, final ArrayType type, final List<SmtTerm> sizes, final State source,
			final Unit successor, final FreshVars fresh) {
		final int levels = sizes.size() - 1;
		final List<ArrayType> types = new ArrayList<>();
		Type current = type;

		for (int l = 0; l <= levels; l++) {
			types.add((ArrayType) current);
			current = ((ArrayType) current).getElementType();
		}

		final List<ChcPredicate> predicates = new ArrayList<>();

		for (int l = 0; l < levels; l++) {
			predicates.add(declare(l, sizes.size()));
		}

		// start: allocate the outer array with null rows, enter the loop of level 0 at row 0.
		final var chain = new Chain(source, fresh);
		final SmtTerm outer = chain.allocate(types.get(0), sizes.get(0));
		chain.setContents(types.get(0), outer, map.defaultContents(types.get(0)));
		final SmtTerm startHead = predicates.get(0).apply(arguments(chain.applyTo(source), sizes, List.of(outer),
				List.of(Smt.ZERO)));

		for (int l = 0; l < levels; l++) {
			emitLevel(l, levels, types, predicates, target, successor);
		}

		return new Start(chain.guards, startHead);
	}

	/** alloc_l(state, d_1..d_j, a_0..a_l, c_0..c_l) */
	private ChcPredicate declare(final int level, final int sizeCount) {
		final var sorts = new ArrayList<SmtSort>(layout.components().stream().map(StateComponent::sort).toList());

		for (int i = 0; i < sizeCount; i++) {
			sorts.add(SmtSort.INT);
		}

		for (int i = 0; i <= level; i++) {
			sorts.add(SmtSort.ADDR);
		}

		for (int i = 0; i <= level; i++) {
			sorts.add(SmtSort.INT);
		}

		final String name = ChcNames.symbol(ChcNames.method(layout.method(), layout.copy()) + "@" + unitIndex + ".alloc"
				+ level);

		return context.system().addPredicate(new ChcPredicate(name, sorts));
	}

	private List<SmtTerm> arguments(final State state, final List<SmtTerm> sizes, final List<SmtTerm> addresses,
			final List<SmtTerm> counters) {
		final var arguments = new ArrayList<SmtTerm>(layout.components().stream().map(state::get).toList());
		arguments.addAll(sizes);
		arguments.addAll(addresses);
		arguments.addAll(counters);

		return arguments;
	}

	/** The "fill" and "done" clauses of the loop of one level (see the class comment). */
	private void emitLevel(final int level, final int levels, final List<ArrayType> types,
			final List<ChcPredicate> predicates, final Local target, final Unit successor) {
		final String where = comment + "   [allocation loop, level " + level + "]";
		final FreshVars fresh = new FreshVars();
		final State state = layout.freshState();
		final List<SmtTerm> sizes = new ArrayList<>();

		for (int i = 0; i <= levels; i++) {
			sizes.add(fresh.var("d", SmtSort.INT));
		}

		final List<SmtTerm> addresses = new ArrayList<>();
		final List<SmtTerm> counters = new ArrayList<>();

		for (int i = 0; i <= level; i++) {
			addresses.add(fresh.var("o", SmtSort.ADDR));
			counters.add(fresh.var("c", SmtSort.INT));
		}

		final SmtTerm at = predicates.get(level).apply(arguments(state, sizes, addresses, counters));
		final SmtTerm array = addresses.get(level);
		final SmtTerm row = counters.get(level);
		final ArrayType childType = (ArrayType) types.get(level).getElementType();

		// fill: allocate the child of row c_l.
		final var chain = new Chain(state, fresh);
		final SmtTerm child = chain.allocate(childType, sizes.get(level + 1));
		chain.setContents(childType, child, map.defaultContents(childType));
		final SmtTerm fillHead;

		if (level + 1 == levels) {
			// The child is a leaf of the allocation: store it in its row and go to the next row.
			setRow(chain, types.get(level), array, row, child);
			fillHead = predicates.get(level).apply(arguments(chain.applyTo(state), sizes, addresses,
					replaceLast(counters, Smt.add(row, Smt.intConst(1)))));
		} else {
			// The child has rows of its own: fill them first (its loop stores it when done).
			fillHead = predicates.get(level + 1).apply(arguments(chain.applyTo(state), sizes,
					append(addresses, child), append(counters, Smt.ZERO)));
		}

		final var fillBody = new ArrayList<SmtTerm>();
		fillBody.add(at);
		fillBody.add(Smt.lt(row, sizes.get(level)));
		fillBody.addAll(chain.guards);
		context.system().addClause(ChcClause.rule(fillBody, fillHead, where + " fill row"));

		// done: all rows of a_l are filled.
		final SmtTerm doneHead;

		if (level == 0) {
			doneHead = state.with(layout.local(target), array).applyTo(layout.predicateOf(successor));
		} else {
			final var parent = new Chain(state, fresh);
			setRow(parent, types.get(level - 1), addresses.get(level - 1), counters.get(level - 1), array);
			final List<SmtTerm> outerCounters = new ArrayList<>(counters.subList(0, level));
			doneHead = predicates.get(level - 1).apply(arguments(parent.applyTo(state), sizes,
					addresses.subList(0, level), replaceLast(outerCounters,
							Smt.add(counters.get(level - 1), Smt.intConst(1)))));
		}

		context.system().addClause(ChcClause.rule(List.of(at, Smt.ge(row, sizes.get(level))), doneHead,
				where + " done"));
	}

	/** Row index of the array at address := child, in %MR. */
	private void setRow(final Chain chain, final ArrayType type, final SmtTerm address, final SmtTerm index,
			final SmtTerm child) {
		final StateComponent component = map.mapFor(type);
		final SmtTerm rows = chain.maps.get(component);
		chain.maps.put(component, Smt.store(rows, address, Smt.store(Smt.select(rows, address), index, child)));
	}

	private static List<SmtTerm> append(final List<SmtTerm> list, final SmtTerm term) {
		final var result = new ArrayList<>(list);
		result.add(term);

		return result;
	}

	private static List<SmtTerm> replaceLast(final List<SmtTerm> list, final SmtTerm term) {
		final var result = new ArrayList<>(list);
		result.set(result.size() - 1, term);

		return result;
	}

}
