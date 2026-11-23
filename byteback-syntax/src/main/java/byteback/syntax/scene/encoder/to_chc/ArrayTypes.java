package byteback.syntax.scene.encoder.to_chc;

import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.HeapDeclaration;
import byteback.syntax.chc.HeapArrayKind;
import soot.ArrayType;
import soot.IntType;
import soot.Local;
import soot.SootMethod;
import soot.Type;
import soot.Unit;
import soot.ValueBox;
import soot.jimple.NewArrayExpr;

/**
 * The array types of the program and their heap object kinds; produces the declare-heap.
 *
 * Only the array types of the selected procedures are declared (not every class of the scene):
 * every additional constructor of the Object sort is a case the solver has to consider on each
 * heap read. int[] keeps the names of example/ByteBackExampleEncoding.smt2 (O_IntArr, IntArr, len)
 * so generated output can be compared with that reference.
 */
public class ArrayTypes {

	private final Map<ArrayType, HeapArrayKind> kinds = new LinkedHashMap<>();

	/**
	 * Collects the one-dimensional array types of the parameters, locals and newarray
	 * expressions of the selected procedures (multidimensional arrays are rejected earlier).
	 * Every array value of the program has one of these types, so every heap.read has a kind.
	 */
	public static ArrayTypes collect(final Selection selection) {
		final var types = new ArrayTypes();

		for (final SootMethod method : selection.procedures()) {
			for (final Type type : method.getParameterTypes()) {
				types.add(type);
			}

			for (final Local local : method.getActiveBody().getLocals()) {
				types.add(local.getType());
			}

			for (final Unit unit : method.getActiveBody().getUnits()) {
				for (final ValueBox box : unit.getUseAndDefBoxes()) {
					if (box.getValue() instanceof final NewArrayExpr newArray) {
						types.add(newArray.getType());
					}
				}
			}
		}

		return types;
	}

	private void add(final Type type) {
		if (type instanceof final ArrayType arrayType && arrayType.numDimensions == 1) {
			kinds.computeIfAbsent(arrayType, ArrayTypes::makeKind);
		}
	}

	/**
	 * The heap object kind of an array type: int[] -> O_IntArr / getIntArr / IntArr / len (the
	 * reference names); any other T[] -> O_Arr_T / getArr_T / Arr_T / len_Arr_T, with the
	 * element type name made symbol-safe (java.lang.String[] -> Arr_java_lang_String).
	 */
	private static HeapArrayKind makeKind(final ArrayType type) {
		if (type.getElementType() instanceof IntType) {
			return new HeapArrayKind("O_IntArr", "getIntArr", "IntArr", "len", "int[]");
		}

		final String adt = "Arr_" + type.getElementType().toString().replaceAll("[^A-Za-z0-9]", "_");

		return new HeapArrayKind("O_" + adt, "get" + adt, adt, "len_" + adt, type.toString());
	}

	public HeapArrayKind kindOf(final Type type) {
		final HeapArrayKind kind = type instanceof final ArrayType arrayType ? kinds.get(arrayType) : null;

		if (kind == null) {
			throw new ChcTranslationException("No heap object kind for type " + type);
		}

		return kind;
	}

	public boolean hasKind(final Type type) {
		return type instanceof final ArrayType arrayType && kinds.containsKey(arrayType);
	}

	/** The declare-heap with all collected kinds, in first-seen order. */
	public HeapDeclaration declaration() {
		return new HeapDeclaration(List.copyOf(kinds.values()));
	}

}
