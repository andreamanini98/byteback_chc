package byteback.syntax.scene.encoder.to_chc;

import java.util.Optional;

import byteback.syntax.scene.type.declaration.member.method.body.Vimp;
import byteback.syntax.scene.type.declaration.member.method.body.value.ArrayPointer;
import byteback.syntax.scene.type.declaration.member.method.body.value.CallExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.FieldPointer;
import byteback.syntax.scene.type.declaration.member.method.reference.ReadRef;
import byteback.syntax.scene.type.declaration.member.method.reference.UnboxRef;
import soot.ArrayType;
import soot.SootField;
import soot.Type;
import soot.Value;
import soot.jimple.ArrayRef;
import soot.jimple.InstanceFieldRef;
import soot.jimple.StaticFieldRef;

/**
 * Recognises the shapes that ByteBack's HeapReadTransformer gives to array reads, so that the
 * dependency on that internal representation is isolated in one class:
 *
 *   unbox(store.read(heap, base, ArrayPointer(index)))     array element  base[index]
 *   store.read(heap, base, FieldPointer(f))                  field          base.f
 *
 * The plain ArrayRef / FieldRef shapes (as in the .vimp dump, before HeapReadTransformer) are
 * accepted too. For a static field, the base of store.read is a TypeToObjectRef call; the
 * FieldRead then has a null base (static fields are not supported yet: the checker rejects them).
 */
public final class HeapAccess {

	/** An array element read: the (unnested) array value and the index value. */
	public record ArrayRead(Value base, Value index) {
	}

	/** A field read: the (unnested) object value (null for a static field) and the field. */
	public record FieldRead(Value base, SootField field) {
	}

	private HeapAccess() {
	}

	/**
	 * The array read represented by the value, if it is one. The heap argument of store.read is
	 * ignored: the backend always reads from the heap of the current state.
	 */
	public static Optional<ArrayRead> asArrayRead(final Value value) {
		final Value unnested = Vimp.v().unnest(value);

		if (unnested instanceof final ArrayRef arrayRef) {
			return Optional.of(new ArrayRead(Vimp.v().unnest(arrayRef.getBase()), arrayRef.getIndex()));
		}

		if (unnested instanceof final CallExpr unbox && unbox.getMethodRef() instanceof UnboxRef
				&& unbox.getArgCount() == 1
				&& Vimp.v().unnest(unbox.getArg(0)) instanceof final CallExpr read
				&& read.getMethodRef() instanceof ReadRef
				&& read.getArgCount() == 3
				&& Vimp.v().unnest(read.getArg(2)) instanceof final ArrayPointer pointer) {
			return Optional.of(new ArrayRead(Vimp.v().unnest(read.getArg(1)), pointer.getIndex()));
		}

		return Optional.empty();
	}

	/** The field read represented by the value, if it is one (see the class comment). */
	public static Optional<FieldRead> asFieldRead(final Value value) {
		final Value unnested = Vimp.v().unnest(value);

		if (unnested instanceof final InstanceFieldRef fieldRef) {
			return Optional.of(new FieldRead(Vimp.v().unnest(fieldRef.getBase()), fieldRef.getField()));
		}

		if (unnested instanceof final StaticFieldRef fieldRef) {
			return Optional.of(new FieldRead(null, fieldRef.getField()));
		}

		if (unnested instanceof final CallExpr read && read.getMethodRef() instanceof ReadRef
				&& read.getArgCount() == 3
				&& Vimp.v().unnest(read.getArg(2)) instanceof final FieldPointer pointer) {
			final SootField field = pointer.getField();

			return Optional.of(new FieldRead(field.isStatic() ? null : Vimp.v().unnest(read.getArg(1)), field));
		}

		return Optional.empty();
	}

	/**
	 * The Java static type of a value. For a heap read the Vimp node's own type is a pointer/box
	 * type (e.g. Box<Pointer<int[]>>), so the type is recomputed: the element type of the array
	 * for base[index], the field type for base.f. Needed where ExprFolder nests a read into
	 * another expression, e.g. "lengthof m[2]" for m[2].length.
	 */
	public static Type staticType(final Value value) {
		final Value unnested = Vimp.v().unnest(value);
		final Optional<ArrayRead> arrayRead = asArrayRead(unnested);

		if (arrayRead.isPresent() && staticType(arrayRead.get().base()) instanceof final ArrayType arrayType) {
			return arrayType.getElementType();
		}

		final Optional<FieldRead> fieldRead = asFieldRead(unnested);

		if (fieldRead.isPresent()) {
			return fieldRead.get().field().getType();
		}

		return unnested.getType();
	}

}
