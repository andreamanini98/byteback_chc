package byteback.syntax.scene.encoder.to_chc;

import java.util.Optional;

import byteback.syntax.scene.type.declaration.member.method.body.Vimp;
import byteback.syntax.scene.type.declaration.member.method.body.value.ArrayPointer;
import byteback.syntax.scene.type.declaration.member.method.body.value.CallExpr;
import byteback.syntax.scene.type.declaration.member.method.reference.ReadRef;
import byteback.syntax.scene.type.declaration.member.method.reference.UnboxRef;
import soot.Value;
import soot.jimple.ArrayRef;

/**
 * Recognises the shapes that ByteBack's HeapReadTransformer gives to array reads, so that the
 * dependency on that internal representation is isolated in one class:
 *
 *   unbox(store.read(heap, base, ArrayPointer(index)))
 *
 * The plain ArrayRef shape (as in the .vimp dump, before HeapReadTransformer) is accepted too.
 */
public final class HeapAccess {

	/** An array element read: the (unnested) array value and the index value. */
	public record ArrayRead(Value base, Value index) {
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

}
