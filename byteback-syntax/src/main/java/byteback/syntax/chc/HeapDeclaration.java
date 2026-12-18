package byteback.syntax.chc;

import java.util.List;

/**
 * The {@code declare-heap} command: one HeapKind per array type and per user class of the program.
 *
 * Only the length of an array lives on the heap: lengths never change, and the contents are kept
 * outside the heap by the array model (Eldarica v2.3 also rejects (Array Int Addr) fields inside
 * declare-heap). Objects of user classes keep all their fields on the heap, so a field write
 * is a heap.write of the whole object.
 */
public record HeapDeclaration(List<HeapKind> kinds) {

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
	 * O_Empty, the value of unallocated addresses), then one ADT per kind with its fields, e.g.
	 * {@code ((C_Point (Point.x Int) (Point.next Addr)))    ; Point} for a class kind. A class
	 * without fields gets a constructor without fields, {@code ((C_Empty))}.
	 */
	public String toSmt() {
		final var builder = new StringBuilder("(declare-heap Heap Addr Range Object O_Empty\n");
		builder.append("  ((Object 0)");

		for (final HeapKind kind : kinds) {
			builder.append(" (").append(kind.adt()).append(" 0)");
		}

		builder.append(")\n  (\n    (");

		for (final HeapKind kind : kinds) {
			builder.append("(").append(kind.constructor()).append(" (").append(kind.getter()).append(' ')
					.append(kind.adt()).append(")) ");
		}

		builder.append("(O_Empty))\n");

		for (final HeapKind kind : kinds) {
			builder.append("    ((").append(kind.adt());

			for (final HeapKind.Field field : kind.fields()) {
				builder.append(" (").append(field.selector()).append(' ').append(field.sort().toSmt()).append(')');
			}

			builder.append("))    ; ").append(kind.description()).append('\n');
		}

		return builder.append("  ))").toString();
	}

}
