package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.HeapClassKind;
import byteback.syntax.chc.HeapKind;
import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtTerm;
import soot.Local;
import soot.RefType;
import soot.SootClass;
import soot.SootField;
import soot.Type;
import soot.Value;
import soot.jimple.InstanceFieldRef;

/**
 * Objects of user classes (milestone C): {@code new C}, field reads and writes, the null check of
 * a method receiver, and reference casts. Every object lives on the heap as one cell holding all
 * its fields (HeapClassKind), so aliasing is handled by the heap theory itself: two references to
 * the same address read and write the same cell.
 *
 * <pre>
 *   x = new C          h := pair_1(heap.alloc h (O_C (C 0 .. false .. null))), x := pair_2(...)
 *   p.f                (C.f (getC (heap.read h p)))                       + obligation "null"
 *   p.f = v            h := (heap.write h p (O_C (C .. v ..)))             + obligation "null"
 *   p.m(..)            obligation "null" on p before the call (NullPointerException)
 *   (T) p              obligation "cast": p is null or an object of a kind of T
 * </pre>
 *
 * Subclasses: a reference of static type A may point to an object of any concrete subclass B,
 * whose kind is different (O_B has its own ADT). A field access therefore considers every kind of
 * the static type that has the field (HeapTypes.kindsOf), with an ite on the testers:
 *   (ite (is-O_A o) (A.f (getA o)) (B.A.f (getB o)))
 * With a single kind (the common case, no subclasses) the term is the plain selector.
 *
 * Java's evaluation order is followed: the base and the value are evaluated (with their own
 * checks) before the null check of the access, as the JVM does for getfield/putfield.
 */
public class ObjectModel {

	private final HeapTypes types;

	public ObjectModel(final HeapTypes types) {
		this.types = types;
	}

	/**
	 * x = new C (the Vimp statement "call x, @thrown := (new @C)"): a fresh cell with every field at
	 * its default value. The constructor (a separate call to C.<init>) then sets the fields.
	 * Allocation itself never throws (out of memory is not modelled), so %thr := false.
	 */
	public State allocate(final Local target, final SootClass sootClass, final State state,
			final StateLayout layout) {
		final HeapClassKind kind = types.classKind(sootClass);
		final SmtTerm pair = Smt.alloc(state.get(layout.heap()), kind.makeDefault());

		return state.with(layout.heap(), Smt.allocHeap(pair)).with(layout.local(target), Smt.allocAddr(pair))
				.with(layout.thrown(), Smt.FALSE);
	}

	/**
	 * The field values of the cell at an address, for each kind it may have. Outside define-funs
	 * each field is bound to a fresh variable by the guard
	 *   (=> (is-O_C o) (= o (O_C (C %f1 .. %fn))))
	 * (the same implication form as the array length, AbstractArrayModel.shape): the clause then
	 * talks about plain variables instead of nested selector terms (C.f (getC (heap.read h p))),
	 * and a field write rebuilds the object from those variables. (Measured: no speed difference
	 * with the selector form on chc-tests; kept for uniformity with arrays and readability.)
	 * In define-funs (inline mode) no variable can be introduced, so the selectors are used.
	 */
	private record Fields(Map<HeapClassKind, List<SmtTerm>> values, List<SmtTerm> guards) {
	}

	private Fields fields(final List<HeapClassKind> kinds, final SmtTerm object, final ValueToChcTranslator translator) {
		final var values = new LinkedHashMap<HeapClassKind, List<SmtTerm>>();
		final var guards = new ArrayList<SmtTerm>();

		for (final HeapClassKind kind : kinds) {
			final var fieldValues = new ArrayList<SmtTerm>();

			for (final HeapKind.Field field : kind.fields()) {
				fieldValues.add(translator.inline() ? kind.select(field, object) : translator.fresh().var("f", field.sort()));
			}

			if (!translator.inline()) {
				guards.add(Smt.implies(kind.test(object), Smt.eq(object, kind.make(fieldValues))));
			}

			values.put(kind, fieldValues);
		}

		return new Fields(values, guards);
	}

	/**
	 * base.f, with the obligation "null" (base is an object having the field). A reference field
	 * read from the heap gets its Java type fact as a guard (null or of a kind of the field type),
	 * except in define-fun bodies (inline mode), which cannot have guards.
	 *
	 * With several possible kinds (subclasses) the value is (ite (is-K1 o) v1 (ite .. vn)): the
	 * last kind needs no test, because the "null" obligation (one of the testers holds) is
	 * assumed on the normal path.
	 */
	public Translation readField(final Value base, final SootField field, final ValueToChcTranslator translator) {
		final Translation address = translator.translate(base);
		final SmtTerm object = Smt.read(translator.heap(), address.term());
		final Map<HeapClassKind, HeapKind.Field> kinds = kindsWithField(HeapAccess.staticType(base), field);
		final List<HeapClassKind> order = new ArrayList<>(kinds.keySet());
		final Fields fields = fields(order, object, translator);

		final HeapClassKind last = order.get(order.size() - 1);
		SmtTerm value = valueOf(fields, last, kinds.get(last));

		for (int i = order.size() - 2; i >= 0; i--) {
			final HeapClassKind kind = order.get(i);
			value = Smt.ite(kind.test(object), valueOf(fields, kind, kinds.get(kind)), value);
		}

		Translation result = Translation.combine(value, address);

		for (final SmtTerm guard : fields.guards()) {
			result = result.withGuard(guard);
		}

		result = result.withObligation(anyOf(order, object), "null");

		if (ChcTypes.isReference(field.getType()) && !translator.inline()) {
			result = result.withGuard(types.typeFact(field.getType(), value, translator.heap()));
		}

		return result;
	}

	/**
	 * base.f = v  ->  h := (heap.write h base (O_C (C %f1 .. v .. %fn))): the cell is rebuilt with
	 * one field replaced (an ite over the kinds if the static type has subclasses), the other
	 * fields being the bound variables of {@link #fields}. Checks: those of base and v, then "null".
	 */
	public ArrayModel.Effect writeField(final InstanceFieldRef target, final Value value, final State state,
			final ValueToChcTranslator translator) {
		final SootField field = target.getField();
		final Translation address = translator.translate(target.getBase());
		final Translation newValue = translator.coerce(translator.translate(value), ChcTypes.sortOf(field.getType()));
		final SmtTerm heap = state.get(translator.layout().heap());
		final SmtTerm object = Smt.read(heap, address.term());
		final Map<HeapClassKind, HeapKind.Field> kinds = kindsWithField(HeapAccess.staticType(target.getBase()), field);
		final List<HeapClassKind> order = new ArrayList<>(kinds.keySet());
		final Fields fields = fields(order, object, translator);

		final HeapClassKind last = order.get(order.size() - 1);
		SmtTerm updated = rebuilt(fields, last, kinds.get(last), newValue.term());

		for (int i = order.size() - 2; i >= 0; i--) {
			final HeapClassKind kind = order.get(i);
			updated = Smt.ite(kind.test(object), rebuilt(fields, kind, kinds.get(kind), newValue.term()), updated);
		}

		Translation checks = Translation.combine(null, address, newValue);

		for (final SmtTerm guard : fields.guards()) {
			checks = checks.withGuard(guard);
		}

		checks = checks.withObligation(anyOf(order, object), "null");

		return new ArrayModel.Effect(checks,
				state.with(translator.layout().heap(), Smt.write(heap, address.term(), updated)));
	}

	/** The bound value of one field of a kind. */
	private static SmtTerm valueOf(final Fields fields, final HeapClassKind kind, final HeapKind.Field field) {
		return fields.values().get(kind).get(kind.fields().indexOf(field));
	}

	/** (O_C (C %f1 .. v .. %fn)): the bound fields of the kind with one of them replaced. */
	private static SmtTerm rebuilt(final Fields fields, final HeapClassKind kind, final HeapKind.Field field,
			final SmtTerm value) {
		final var values = new ArrayList<>(fields.values().get(kind));
		values.set(kind.fields().indexOf(field), value);

		return kind.make(values);
	}

	/**
	 * "receiver is a non-null object of the declaring class of the method" (the JVM throws a
	 * NullPointerException otherwise): the obligation of an instance call.
	 */
	public SmtTerm nonNull(final SootClass declaringClass, final SmtTerm receiver, final SmtTerm heap) {
		return types.instanceTest(declaringClass.getType(), Smt.read(heap, receiver));
	}

	/**
	 * (T) x for reference types: obligation "cast" (x is null or of a kind of T), as the JVM
	 * throws a ClassCastException otherwise. An upcast (the static type of x is already a subtype
	 * of T) has no obligation.
	 */
	public Translation cast(final Translation operand, final Type from, final Type to, final SmtTerm heap) {
		if (isSubtype(from, to)) {
			return operand;
		}

		return operand.withObligation(Smt.or(Smt.eq(operand.term(), Smt.NULL),
				types.instanceTest(to, Smt.read(heap, operand.term()))), "cast");
	}

	/** The class kinds a reference of the static type may point to that have the field. */
	private Map<HeapClassKind, HeapKind.Field> kindsWithField(final Type staticType, final SootField field) {
		final Map<HeapClassKind, HeapKind.Field> all = types.kindsWithField(field);
		final List<HeapKind> possible = types.kindsOf(staticType);
		all.keySet().retainAll(possible);

		if (all.isEmpty()) {
			throw new ChcTranslationException("No object kind of type " + staticType + " has field " + field);
		}

		return all;
	}

	private static SmtTerm anyOf(final List<HeapClassKind> kinds, final SmtTerm object) {
		return Smt.or(kinds.stream().map((kind) -> kind.test(object)).toList());
	}

	/** Java subtyping between reference types, as far as the backend needs it. */
	private static boolean isSubtype(final Type from, final Type to) {
		if (from.equals(to)) {
			return true;
		}

		if (from instanceof final RefType fromRef && to instanceof final RefType toRef && fromRef.hasSootClass()
				&& toRef.hasSootClass()) {
			return HeapTypes.isSubclass(fromRef.getSootClass(), toRef.getSootClass());
		}

		return false;
	}

}
