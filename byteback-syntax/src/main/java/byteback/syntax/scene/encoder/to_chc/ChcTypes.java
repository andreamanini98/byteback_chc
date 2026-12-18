package byteback.syntax.scene.encoder.to_chc;

import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.smt.SmtSort;
import soot.ArrayType;
import soot.BooleanType;
import soot.ByteType;
import soot.CharType;
import soot.IntType;
import soot.LongType;
import soot.RefType;
import soot.ShortType;
import soot.SootClass;
import soot.Type;

/**
 * Java types supported by the CHC backend and their SMT sorts.
 *
 * boolean -> Bool; byte, short, char, int, long -> Int (with range facts / checks depending on the
 * integer mode); arrays and objects of user classes -> Addr (they live on the heap).
 *
 * A user class is a class of the analysed program, as opposed to the Java library and to
 * ByteBack's specification library (BBLib): only user classes get a heap kind (HeapClassKind);
 * library types such as String are not supported, except as opaque array elements (String[] args).
 */
public final class ChcTypes {

	private ChcTypes() {
	}

	public static boolean isIntegral(final Type type) {
		return type instanceof ByteType || type instanceof ShortType || type instanceof CharType
				|| type instanceof IntType || type instanceof LongType;
	}

	public static boolean isScalar(final Type type) {
		return type instanceof BooleanType || isIntegral(type);
	}

	/** One-dimensional array of a scalar type: the only arrays whose elements can be accessed. */
	public static boolean isScalarArray(final Type type) {
		return type instanceof final ArrayType arrayType && arrayType.numDimensions == 1
				&& isScalar(arrayType.getElementType());
	}

	/** A class of the analysed program (not java.*, not BBLib, not a phantom class). */
	public static boolean isUserClass(final SootClass sootClass) {
		return !sootClass.isPhantom() && !sootClass.isJavaLibraryClass()
				&& !sootClass.getName().startsWith("byteback.specification.");
	}

	/** The type of a reference to an object of a user class. */
	public static boolean isUserClassType(final Type type) {
		return type instanceof final RefType refType && refType.hasSootClass() && isUserClass(refType.getSootClass());
	}

	/** References the backend can represent: arrays and objects of user classes (sort Addr). */
	public static boolean isReference(final Type type) {
		return type instanceof ArrayType || isUserClassType(type);
	}

	/** Types that can be stored in a state component. */
	public static boolean isEncodable(final Type type) {
		return isScalar(type) || isReference(type);
	}

	public static SmtSort sortOf(final Type type) {
		if (type instanceof BooleanType) {
			return SmtSort.BOOL;
		}

		if (isIntegral(type)) {
			return SmtSort.INT;
		}

		if (isReference(type)) {
			return SmtSort.ADDR;
		}

		throw new ChcTranslationException("No SMT sort for type " + type);
	}

}
