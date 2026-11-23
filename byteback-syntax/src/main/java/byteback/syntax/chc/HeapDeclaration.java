package byteback.syntax.chc;

import java.util.List;

/**
 * The {@code declare-heap} command: one HeapArrayKind per array type of the program.
 *
 * Only the length of an array lives on the heap. Lengths never change, so the heap is only
 * extended by heap.alloc and never written; the contents are kept outside the heap (Eldarica
 * v2.3 also rejects (Array Int Addr) fields inside declare-heap).
 */
public record HeapDeclaration(List<HeapArrayKind> kinds) {

	public HeapDeclaration {
		kinds = List.copyOf(kinds);
	}

	/**
	 * The declare-heap command (Eldarica syntax). For int[] alone it prints:
	 *
	 * <pre>
	 * (declare-heap Heap Addr Range Object O_Empty
	 *   ((Object 0) (IntArr 0))
	 *   (
	 *     ((O_IntArr (getIntArr IntArr)) (O_Empty))
	 *     ((IntArr (len Int)))    ; int[]
	 *   ))
	 * </pre>
	 *
	 * i.e. the sort names (heap, address, range, object, default object), the data types with
	 * their arities, then the constructors: first those of Object (one wrapper per kind plus
	 * O_Empty, the value of unallocated addresses), then one single-field ADT per kind.
	 */
	public String toSmt() {
		final var builder = new StringBuilder("(declare-heap Heap Addr Range Object O_Empty\n");
		builder.append("  ((Object 0)");

		for (final HeapArrayKind kind : kinds) {
			builder.append(" (").append(kind.adt()).append(" 0)");
		}

		builder.append(")\n  (\n    (");

		for (final HeapArrayKind kind : kinds) {
			builder.append("(").append(kind.constructor()).append(" (").append(kind.getter()).append(' ')
					.append(kind.adt()).append(")) ");
		}

		builder.append("(O_Empty))\n");

		for (final HeapArrayKind kind : kinds) {
			builder.append("    ((").append(kind.adt()).append(" (").append(kind.lengthField())
					.append(" Int)))    ; ").append(kind.description()).append('\n');
		}

		return builder.append("  ))").toString();
	}

}
