package byteback.syntax.scene.encoder.to_chc;

import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.smt.SmtSort;
import soot.ArrayType;
import soot.BooleanType;
import soot.ByteType;
import soot.CharType;
import soot.IntType;
import soot.LongType;
import soot.ShortType;
import soot.Type;

/**
 * Java types supported by the CHC backend and their SMT sorts.
 *
 * boolean -> Bool; byte, short, char, int, long -> Int (with range facts / checks depending on the
 * integer mode); arrays -> Addr (the array object lives on the heap).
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

	/** Types that can be stored in a state component. */
	public static boolean isEncodable(final Type type) {
		return isScalar(type) || type instanceof ArrayType;
	}

	public static SmtSort sortOf(final Type type) {
		if (type instanceof BooleanType) {
			return SmtSort.BOOL;
		}

		if (isIntegral(type)) {
			return SmtSort.INT;
		}

		if (type instanceof ArrayType) {
			return SmtSort.ADDR;
		}

		throw new ChcTranslationException("No SMT sort for type " + type);
	}

}
