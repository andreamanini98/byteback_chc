package byteback.syntax.scene.encoder.to_chc;

import byteback.syntax.scene.type.declaration.member.method.body.Vimp;
import byteback.syntax.scene.type.declaration.member.method.body.unit.CallStmt;
import byteback.syntax.scene.type.declaration.member.method.body.value.ReturnRef;
import soot.ArrayType;
import soot.Body;
import soot.Local;
import soot.SootMethod;
import soot.Type;
import soot.Unit;
import soot.Value;
import soot.jimple.ArrayRef;
import soot.jimple.AssignStmt;
import soot.jimple.FieldRef;
import soot.jimple.NewMultiArrayExpr;
import soot.toolkits.graph.BriefUnitGraph;
import soot.toolkits.scalar.SimpleLiveLocals;

/**
 * Decides whether the split array model is sound for the program: every array must be reachable
 * through a single live local at any time, and must only contain scalars. The answer selects the
 * array model (SceneToChcEncoder): split if safe, map otherwise (--chc-array-model auto), or an
 * error U10 if the user forced the split model.
 *
 * The analysis is syntactic and conservative on purpose: answering "unsafe" for a safe program only
 * costs performance (the map model is used), answering "safe" for an aliasing program would be
 * unsound. Unsafe (the first reason found is reported in the output header):
 * - an array of references (multidimensional arrays, arrays of objects) or a newmultiarray: the
 *   rows are themselves arrays reachable from the outer array;
 * - an array passed to a call, returned, or obtained from a call (two methods see it);
 * - an array stored in or read from a field or an array element (it is reachable from the heap);
 * - "b = a" between array locals when a is still live afterwards (a move is fine);
 * - an entry method with two or more array parameters (the caller may pass the same array twice).
 */
public class OwnershipAnalysis {

	/** The verdict: whether the split model is sound, and why not. */
	public record Result(boolean splitSafe, String reason) {

		static final Result SAFE = new Result(true, "no array can be aliased");

		static Result unsafe(final String reason) {
			return new Result(false, reason);
		}

	}

	public Result analyse(final Selection selection) {
		for (final SootMethod method : selection.procedures()) {
			final Result result = analyse(method, selection.entries().contains(method));

			if (!result.splitSafe()) {
				return result;
			}
		}

		return Result.SAFE;
	}

	/**
	 * One procedure. Liveness (Soot's SimpleLiveLocals on the unit graph) distinguishes a move
	 * "b = a" with a dead afterwards, which javac generates often and is harmless, from a real
	 * copy that would create two references to the same array.
	 */
	private Result analyse(final SootMethod method, final boolean isEntry) {
		final Body body = method.getActiveBody();
		final String name = method.getDeclaringClass().getShortName() + "." + method.getName();
		final long arrayParameters = method.getParameterTypes().stream().filter((type) -> type instanceof ArrayType)
				.count();

		if (isEntry && arrayParameters > 1) {
			return Result.unsafe("entry method " + name + " has " + arrayParameters + " array parameters (they may alias)");
		}

		for (final Local local : body.getLocals()) {
			if (local.getType() instanceof final ArrayType arrayType
					&& ChcTypes.isReference(arrayType.getElementType())) {
				return Result.unsafe("array of references " + arrayType + " in " + name);
			}
		}

		final var liveLocals = new SimpleLiveLocals(new BriefUnitGraph(body));

		for (final Unit unit : body.getUnits()) {
			if (unit instanceof final CallStmt call) {
				final String callee = call.getInvokeExpr().getMethodRef().getName();

				for (final Value argument : call.getInvokeExpr().getArgs()) {
					if (isArray(argument)) {
						return Result.unsafe("array passed to " + callee + " in " + name);
					}
				}

				for (final Value target : call.getTargets()) {
					if (isArray(target)) {
						return Result.unsafe("array returned by " + callee + " in " + name);
					}
				}
			}

			if (unit instanceof final AssignStmt assign) {
				final Value left = assign.getLeftOp();
				final Value right = Vimp.v().unnest(assign.getRightOp());

				if (right instanceof NewMultiArrayExpr) {
					return Result.unsafe("multidimensional array in " + name);
				}

				if (left instanceof ReturnRef && isArray(right)) {
					return Result.unsafe("array returned by " + name);
				}

				if ((left instanceof FieldRef || left instanceof ArrayRef) && isArray(right)) {
					return Result.unsafe("array stored in the heap in " + name);
				}

				if (left instanceof Local && isArray(left) && HeapAccess.asFieldRead(right).isPresent()) {
					return Result.unsafe("array read from a field in " + name);
				}

				if (left instanceof Local && right instanceof final Local source && isArray(source)
						&& liveLocals.getLiveLocalsAfter(unit).contains(source)) {
					return Result.unsafe("array copied while both references stay in use in " + name);
				}
			}
		}

		return Result.SAFE;
	}

	private static boolean isArray(final Value value) {
		final Type type = Vimp.v().unnest(value).getType();

		return type instanceof ArrayType;
	}

}
