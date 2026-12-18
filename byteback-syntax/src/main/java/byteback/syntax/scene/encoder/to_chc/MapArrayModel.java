package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.EnumMap;
import java.util.List;
import java.util.Map;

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

/**
 * The alias-safe array model (plan 7.5, step 12): the contents of ALL arrays live in global maps
 * from addresses to SMT arrays, one map per element sort (SMT arrays are typed):
 *
 * <pre>
 *   %MI : (Array Addr (Array Int Int))    arrays of byte, short, char, int, long
 *   %MB : (Array Addr (Array Int Bool))   arrays of boolean
 *   %MR : (Array Addr (Array Int Addr))   arrays of references: rows of multidimensional arrays
 *                                         (int[][]), arrays of objects (Point[])
 * </pre>
 *
 * Only the maps needed by the program's array types are created. They are global components
 * (GlobalLayout), so they flow through calls like the heap: an array passed to a method, returned,
 * stored in a field or in another array keeps its contents, because the contents are found through
 * the address, not through a local. Two locals holding the same address see the same contents:
 *
 * <pre>
 *   a[i]       ->  (select (select %MI a) i)                    + null and bounds obligations
 *   a[i] = v   ->  %MI := (store %MI a (store (select %MI a) i v))
 *   new int[n] ->  heap.alloc as in the split model, %MI := (store %MI x ((as const ..) 0))
 *   b = a      ->  b := a                                         (contents shared by address)
 * </pre>
 *
 * A reference read from %MR gets the Java type fact as a guard: it is null or an object of a kind
 * of the element type (e.g. a row of an int[][] is null or an int[]). Without it every row access
 * would have a spurious "row is not an int array" counterexample.
 *
 * Multidimensional allocation (newmultiarray) is done by MultiArrayAllocator with the helpers
 * {@link #mapFor}, {@link #defaultContents} and {@link #allocateArray}.
 *
 * Limitation: contracts and behaviors cannot read array contents (they receive the heap, not the
 * maps); the support checker rejects array element accesses in specifications.
 */
public class MapArrayModel extends AbstractArrayModel {

	/** The element sorts that have a contents map. */
	private enum ElementSort {
		INT("MI", SmtSort.INT), BOOL("MB", SmtSort.BOOL), REF("MR", SmtSort.ADDR);

		final String name;

		final SmtSort sort;

		ElementSort(final String name, final SmtSort sort) {
			this.name = name;
			this.sort = sort;
		}
	}

	private final Map<ElementSort, StateComponent> maps = new EnumMap<>(ElementSort.class);

	/** Creates the maps needed by the array types of the program (HeapTypes). */
	public MapArrayModel(final HeapTypes types) {
		super(types);

		for (final ArrayType type : types.arrayTypes()) {
			final ElementSort sort = elementSort(type);

			if (sort != null && !maps.containsKey(sort)) {
				maps.put(sort, new StateComponent(ChcNames.system(sort.name),
						SmtSort.array(SmtSort.ADDR, SmtSort.array(SmtSort.INT, sort.sort)), StateComponent.Kind.GLOBAL,
						null));
			}
		}
	}

	/** The map holding the elements of arrays of this type; null for opaque element types (String). */
	private static ElementSort elementSort(final ArrayType type) {
		final Type element = type.getElementType();

		if (element instanceof BooleanType) {
			return ElementSort.BOOL;
		}

		if (ChcTypes.isIntegral(element)) {
			return ElementSort.INT;
		}

		if (ChcTypes.isReference(element)) {
			return ElementSort.REF;
		}

		return null;
	}

	@Override
	public String description() {
		return "map (contents of all arrays in global maps from addresses to SMT arrays; alias-safe)";
	}

	@Override
	public List<StateComponent> globalComponents() {
		return new ArrayList<>(maps.values());
	}

	/** No per-local contents: they are found through the address in the global maps. */
	@Override
	public StateComponent contentsComponent(final Local local, final String rawName) {
		return null;
	}

	/** The global map holding the contents of arrays of the given type. */
	public StateComponent mapFor(final Type type) {
		final ElementSort sort = type instanceof final ArrayType arrayType ? elementSort(arrayType) : null;
		final StateComponent map = sort == null ? null : maps.get(sort);

		if (map == null) {
			throw new ChcTranslationException("No contents map for arrays of type " + type);
		}

		return map;
	}

	/** The contents of a new array of this type: Java's default element (0, false or null) everywhere. */
	public SmtTerm defaultContents(final ArrayType type) {
		final SmtSort element = mapFor(type).sort().element().element();
		final SmtTerm value = element.equals(SmtSort.BOOL) ? Smt.FALSE
				: element.equals(SmtSort.ADDR) ? Smt.NULL : Smt.ZERO;

		return Smt.constArray(SmtSort.INT, value);
	}

	/**
	 * a[i] -> (select (select M a) i), with obligations "null" and "bounds" (JVM order: array and
	 * index evaluated first). A reference element gets its Java type fact as a guard.
	 */
	@Override
	public Translation read(final Value base, final Value index, final ValueToChcTranslator translator) {
		final Value array = Vimp.v().unnest(base);
		final Translation address = translator.translate(array);
		final Translation indexTranslation = translator.toInt(translator.translate(index));
		final Translation shape = shape(HeapAccess.staticType(array), Translation.of(address.term()), translator);
		final Translation checked = bounds(shape, indexTranslation);
		final SmtTerm map = translator.state().get(mapFor(HeapAccess.staticType(array)));
		final SmtTerm element = Smt.select(Smt.select(map, address.term()), indexTranslation.term());
		Translation result = Translation.combine(element, address, indexTranslation, checked);
		final Type elementType = ((ArrayType) HeapAccess.staticType(array)).getElementType();

		if (ChcTypes.isReference(elementType) && !translator.inline()) {
			result = result.withGuard(types.typeFact(elementType, element, translator.heap()));
		}

		return result;
	}

	/** a[i] = v  ->  M := (store M a (store (select M a) i v)); the heap is unchanged. */
	@Override
	public Effect write(final ArrayRef target, final Value value, final State state,
			final ValueToChcTranslator translator) {
		final Value array = Vimp.v().unnest(target.getBase());
		final StateComponent map = mapFor(HeapAccess.staticType(array));
		final Translation address = translator.translate(array);
		final Translation index = translator.toInt(translator.translate(target.getIndex()));
		final Translation element = translator.coerce(translator.translate(value), map.sort().element().element());
		final Translation shape = shape(HeapAccess.staticType(array), Translation.of(address.term()), translator);
		final Translation checked = bounds(shape, index);
		final Translation all = Translation.combine(element.term(), address, index, element, checked);
		final SmtTerm contents = Smt.select(state.get(map), address.term());
		final SmtTerm stored = Smt.store(state.get(map), address.term(),
				Smt.store(contents, index.term(), element.term()));

		return new Effect(all, state.with(map, stored));
	}

	/**
	 * x = newarray (T)[n]  ->  obligation n >= 0 ("negsize"), then
	 *   %h := (heap.heapAddrPair_1 (heap.alloc %h (O_T (T n))))
	 *   x  := (heap.heapAddrPair_2 (heap.alloc %h (O_T (T n))))
	 *   M  := (store M x <default contents>)
	 * The address is fresh, so the map's old value there is arbitrary: it must be reset.
	 */
	@Override
	public Effect allocate(final Local target, final NewArrayExpr expression, final State state,
			final ValueToChcTranslator translator) {
		final Translation size = translator.toInt(translator.translate(expression.getSize()));
		final Translation checked = size.withObligation(Smt.ge(size.term(), Smt.ZERO), "negsize");
		final ArrayType type = (ArrayType) expression.getType();
		final HeapArrayKind kind = types.arrayKind(type);
		final SmtTerm pair = Smt.alloc(state.get(translator.layout().heap()), kind.make(size.term()));
		final SmtTerm address = Smt.allocAddr(pair);
		State result = state.with(translator.layout().heap(), Smt.allocHeap(pair))
				.with(translator.layout().local(target), address);

		if (elementSort(type) != null) {
			final StateComponent map = mapFor(type);
			result = result.with(map, Smt.store(state.get(map), address, defaultContents(type)));
		}

		return new Effect(checked, result);
	}

	/** x = e (array value: local, null, row m[i], field p.f): only the address is copied. */
	@Override
	public Effect copy(final Local target, final Value source, final State state,
			final ValueToChcTranslator translator) {
		final StateComponent component = translator.layout().local(target);
		final Translation value = translator.coerce(translator.translate(source), component.sort());

		return new Effect(value, state.with(component, value.term()));
	}

	/** Result of allocating one array with fresh variables (used by MultiArrayAllocator). */
	public record Allocation(SmtTerm heap, SmtTerm address, List<SmtTerm> guards) {
	}

	/**
	 * Allocates one array of the given type and length on {@code heap}, naming the new heap and the
	 * new address with fresh variables bound by guards:
	 *   (= %hK (heap.heapAddrPair_1 (heap.alloc heap (O_T (T length)))))
	 *   (= %aK (heap.heapAddrPair_2 (heap.alloc heap (O_T (T length)))))
	 * Fresh variables keep the clauses of a multidimensional allocation linear in size (each
	 * allocation refers to the previous heap by name, not by its whole term).
	 */
	public Allocation allocateArray(final SmtTerm heap, final ArrayType type, final SmtTerm length,
			final FreshVars fresh) {
		final SmtTerm pair = Smt.alloc(heap, types.arrayKind(type).make(length));
		final SmtTerm newHeap = fresh.var("h", SmtSort.HEAP);
		final SmtTerm address = fresh.var("a", SmtSort.ADDR);

		return new Allocation(newHeap, address,
				List.of(Smt.eq(newHeap, Smt.allocHeap(pair)), Smt.eq(address, Smt.allocAddr(pair))));
	}

	/** True if arrays of this type have a contents map (false for opaque element types). */
	public boolean hasMap(final ArrayType type) {
		return elementSort(type) != null && maps.containsKey(elementSort(type));
	}

}
