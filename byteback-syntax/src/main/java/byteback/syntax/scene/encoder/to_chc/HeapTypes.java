package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.HeapArrayKind;
import byteback.syntax.chc.HeapClassKind;
import byteback.syntax.chc.HeapDeclaration;
import byteback.syntax.chc.HeapKind;
import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtTerm;
import byteback.syntax.scene.type.declaration.member.method.body.unit.CallStmt;
import byteback.syntax.scene.type.declaration.member.method.body.value.TypeConstant;
import byteback.syntax.scene.type.declaration.member.method.reference.NewRef;
import soot.ArrayType;
import soot.IntType;
import soot.Local;
import soot.RefType;
import soot.Scene;
import soot.SootClass;
import soot.SootField;
import soot.SootMethod;
import soot.Type;
import soot.Unit;
import soot.Value;
import soot.ValueBox;
import soot.jimple.CastExpr;
import soot.jimple.FieldRef;
import soot.jimple.NewArrayExpr;
import soot.jimple.NewMultiArrayExpr;

/**
 * The heap kinds of the program (replaces the former ArrayTypes): one HeapArrayKind per array type
 * and one HeapClassKind per concrete user class, which together produce the declare-heap.
 *
 * Only the types that the selected methods can manipulate are declared (not every class of the
 * scene): every constructor of the Object sort is a case the solver must consider on each heap
 * read. The set is closed under "element type of an array" (int[][] needs int[]) and "type of a
 * field of a declared class" (Point.next needs Point), and every declared class type brings its
 * concrete user subclasses (a variable of type A may hold a B).
 *
 * The class also answers the type questions of the encoding:
 * - which kinds a value of a static Java type may have (kindsOf: the type itself for arrays, every
 *   concrete subclass for classes), used by null checks, field accesses and casts;
 * - the Java type fact of a reference read from the heap (typeFact): null or of a kind of its
 *   static type. Java's type system guarantees it, and without it every field or row read from an
 *   arbitrary heap would have spurious "not an object of this class" counterexamples.
 *
 * Closed-world assumption: the subclasses of a type are those loaded in the scene. Array
 * covariance (a B[] stored in an A[] variable) is not modelled: the array kind is that of the
 * static type, so such a program gets a (spurious) "null" counterexample, never a wrong "sat".
 */
public class HeapTypes {

	private final Map<ArrayType, HeapArrayKind> arrays = new LinkedHashMap<>();

	private final Map<SootClass, HeapClassKind> classes = new LinkedHashMap<>();

	/** For each class kind, the SMT field of each Java field (including inherited ones). */
	private final Map<SootClass, Map<SootField, HeapKind.Field>> fields = new HashMap<>();

	/** Collects the kinds of the types used by the selected procedures and behaviors. */
	public static HeapTypes collect(final Selection selection) {
		final var collector = new Collector();

		for (final SootMethod method : selection.procedures()) {
			collector.addMethod(method);
		}

		for (final SootMethod behavior : selection.behaviors()) {
			collector.addMethod(behavior);
		}

		return collector.build();
	}

	// ---------------------------------------------------------------------------------------------
	// Queries
	// ---------------------------------------------------------------------------------------------

	/** The kind of an array type; fails if the type was not collected (a collector bug). */
	public HeapArrayKind arrayKind(final Type type) {
		final HeapArrayKind kind = type instanceof final ArrayType arrayType ? arrays.get(arrayType) : null;

		if (kind == null) {
			throw new ChcTranslationException("No heap object kind for type " + type);
		}

		return kind;
	}

	/** All collected array types (any dimension), in first-seen order. */
	public List<ArrayType> arrayTypes() {
		return List.copyOf(arrays.keySet());
	}

	public boolean hasArrayKind(final Type type) {
		return type instanceof final ArrayType arrayType && arrays.containsKey(arrayType);
	}

	/** The kind of the objects created by "new C"; fails for abstract or unknown classes. */
	public HeapClassKind classKind(final SootClass sootClass) {
		final HeapClassKind kind = classes.get(sootClass);

		if (kind == null) {
			throw new ChcTranslationException("No heap object kind for class " + sootClass.getName());
		}

		return kind;
	}

	/**
	 * The kinds a non-null value of the given static type can have: the array kind for an array
	 * type, the kinds of all concrete subclasses (the class included) for a class type, none for
	 * other types.
	 */
	public List<HeapKind> kindsOf(final Type type) {
		if (type instanceof final ArrayType arrayType) {
			final HeapArrayKind kind = arrays.get(arrayType);

			return kind == null ? List.of() : List.of(kind);
		}

		if (ChcTypes.isUserClassType(type)) {
			final SootClass sootClass = ((RefType) type).getSootClass();
			final var result = new ArrayList<HeapKind>();

			classes.forEach((candidate, kind) -> {
				if (isSubclass(candidate, sootClass)) {
					result.add(kind);
				}
			});

			return result;
		}

		return List.of();
	}

	/**
	 * The class kinds that contain the given instance field (classes declaring or inheriting it),
	 * with the SMT field of each: a field access p.f on an object of any of these kinds.
	 */
	public Map<HeapClassKind, HeapKind.Field> kindsWithField(final SootField field) {
		final var result = new LinkedHashMap<HeapClassKind, HeapKind.Field>();

		classes.forEach((sootClass, kind) -> {
			final HeapKind.Field smtField = fields.get(sootClass).get(field);

			if (smtField != null) {
				result.put(kind, smtField);
			}
		});

		return result;
	}

	/**
	 * (or (is-K1 o) .. (is-Kn o)) over the kinds of the static type: "o is a non-null value of
	 * this type". False if the type has no kind (then only null values exist).
	 */
	public SmtTerm instanceTest(final Type type, final SmtTerm object) {
		return Smt.or(kindsOf(type).stream().map((kind) -> kind.test(object)).toList());
	}

	/**
	 * The Java type fact of a reference r of static type T read from the heap h:
	 * (or (= r null) (is-K1 (heap.read h r)) ..). True for non-reference types.
	 */
	public SmtTerm typeFact(final Type type, final SmtTerm reference, final SmtTerm heap) {
		if (!ChcTypes.isReference(type)) {
			return Smt.TRUE;
		}

		return Smt.or(Smt.eq(reference, Smt.NULL), instanceTest(type, Smt.read(heap, reference)));
	}

	/** The declare-heap with all kinds: arrays first, then classes, in first-seen order. */
	public HeapDeclaration declaration() {
		final var kinds = new ArrayList<HeapKind>(arrays.values());
		kinds.addAll(classes.values());

		return new HeapDeclaration(kinds);
	}

	/** True if sub is sup or a (transitive) subclass of it. */
	public static boolean isSubclass(final SootClass sub, final SootClass sup) {
		for (SootClass current = sub; current != null;
				current = current.hasSuperclass() ? current.getSuperclass() : null) {
			if (current.equals(sup)) {
				return true;
			}
		}

		return false;
	}

	// ---------------------------------------------------------------------------------------------
	// Collection
	// ---------------------------------------------------------------------------------------------

	/**
	 * Gathers the types used by the program and closes the set (element types, field types,
	 * subclasses), then names the kinds. A worklist, since a field type can bring a new class
	 * whose fields bring further types.
	 */
	private static final class Collector {

		private final Set<ArrayType> arrayTypes = new LinkedHashSet<>();

		private final Set<SootClass> classTypes = new LinkedHashSet<>();

		private final Deque<Type> work = new ArrayDeque<>();

		void addMethod(final SootMethod method) {
			method.getParameterTypes().forEach(this::add);
			add(method.getReturnType());

			if (!method.isStatic()) {
				add(method.getDeclaringClass().getType());
			}

			if (!method.hasActiveBody()) {
				return;
			}

			for (final Local local : method.getActiveBody().getLocals()) {
				add(local.getType());
			}

			for (final Unit unit : method.getActiveBody().getUnits()) {
				if (unit instanceof final CallStmt call && call.getInvokeExpr().getMethodRef() instanceof NewRef
						&& call.getInvokeExpr().getArgCount() == 1
						&& call.getInvokeExpr().getArg(0) instanceof final TypeConstant constant) {
					add(constant.type);
				}

				for (final ValueBox box : unit.getUseAndDefBoxes()) {
					addValue(box.getValue());
				}
			}
		}

		private void addValue(final Value value) {
			if (value instanceof final NewArrayExpr newArray) {
				add(newArray.getType());
			} else if (value instanceof final NewMultiArrayExpr newMultiArray) {
				add(newMultiArray.getBaseType());
			} else if (value instanceof final CastExpr cast) {
				add(cast.getCastType());
			} else if (value instanceof final FieldRef fieldRef) {
				add(fieldRef.getFieldRef().type());
				add(fieldRef.getFieldRef().declaringClass().getType());
			}
		}

		void add(final Type type) {
			work.add(type);

			while (!work.isEmpty()) {
				final Type next = work.pop();

				if (next instanceof final ArrayType arrayType) {
					if (arrayTypes.add(arrayType)) {
						// int[][] -> int[] -> int: rows of a multidimensional array are arrays too.
						work.add(arrayType.getElementType());
					}
				} else if (ChcTypes.isUserClassType(next)) {
					final SootClass sootClass = ((RefType) next).getSootClass();

					if (classTypes.add(sootClass)) {
						// The fields of the class (and of its superclasses) may hold further types.
						for (SootClass c = sootClass; c != null && ChcTypes.isUserClass(c);
								c = c.hasSuperclass() ? c.getSuperclass() : null) {
							for (final SootField field : c.getFields()) {
								if (!field.isStatic()) {
									work.add(field.getType());
								}
							}
						}

						// A variable of type C may hold any subclass of C (closed world: the
						// subclasses loaded in the scene).
						for (final SootClass candidate : List.copyOf(Scene.v().getClasses())) {
							if (ChcTypes.isUserClass(candidate) && !candidate.equals(sootClass)
									&& isSubclass(candidate, sootClass)) {
								work.add(candidate.getType());
							}
						}
					}
				}
			}
		}

		HeapTypes build() {
			final var types = new HeapTypes();

			for (final ArrayType arrayType : arrayTypes) {
				types.arrays.put(arrayType, arrayKind(arrayType));
			}

			for (final SootClass sootClass : classTypes) {
				// Interfaces and abstract classes have no objects of their own (no kind); their
				// values are objects of their concrete subclasses.
				if (sootClass.isInterface() || sootClass.isAbstract()) {
					continue;
				}

				final String base = className(sootClass);
				final var smtFields = new ArrayList<HeapKind.Field>();
				final var byField = new LinkedHashMap<SootField, HeapKind.Field>();

				for (final SootClass owner : hierarchy(sootClass)) {
					for (final SootField field : owner.getFields()) {
						if (field.isStatic() || !ChcTypes.isEncodable(field.getType())) {
							// Unsupported field types (String, float, ...) are left out of the
							// object; the support checker rejects every access to them.
							continue;
						}

						final String selector = owner.equals(sootClass)
								? base + "." + field.getName()
								: base + "." + className(owner) + "." + field.getName();
						final var smtField = new HeapKind.Field(ChcNames.symbol(selector),
								ChcTypes.sortOf(field.getType()));
						smtFields.add(smtField);
						byField.put(field, smtField);
					}
				}

				final String adt = "C_" + base;
				types.classes.put(sootClass, new HeapClassKind("O_" + adt, "get" + adt, adt, smtFields,
						sootClass.getName()));
				types.fields.put(sootClass, byField);
			}

			return types;
		}

		/** The user classes from the top of the hierarchy down to sootClass (field layout order). */
		private static List<SootClass> hierarchy(final SootClass sootClass) {
			final var result = new ArrayList<SootClass>();

			for (SootClass c = sootClass; c != null && ChcTypes.isUserClass(c);
					c = c.hasSuperclass() ? c.getSuperclass() : null) {
				result.add(0, c);
			}

			return result;
		}

		/**
		 * The heap object kind of an array type: int[] -> O_IntArr / getIntArr / IntArr / len (the
		 * reference names); any other T[] -> O_Arr_T / getArr_T / Arr_T / len_Arr_T, with T made
		 * symbol-safe and array element types written with their dimension count, e.g.
		 * boolean[] -> Arr_boolean, int[][] -> Arr_int_1, Point[] -> Arr_Point.
		 */
		private static HeapArrayKind arrayKind(final ArrayType type) {
			if (type.numDimensions == 1 && type.baseType instanceof IntType) {
				return new HeapArrayKind("O_IntArr", "getIntArr", "IntArr", "len", "int[]");
			}

			final Type element = type.getElementType();
			final String elementName = element instanceof final ArrayType elementArray
					? safe(elementArray.baseType.toString()) + "_" + elementArray.numDimensions
					: safe(element.toString());
			final String adt = "Arr_" + elementName;

			return new HeapArrayKind("O_" + adt, "get" + adt, adt, "len_" + adt, type.toString());
		}

		/** The symbol-safe name of a class: its full name with '.' and '$' replaced by '_'. */
		private static String className(final SootClass sootClass) {
			return safe(sootClass.getName());
		}

		private static String safe(final String name) {
			return name.replaceAll("[^A-Za-z0-9]", "_");
		}

	}

}
