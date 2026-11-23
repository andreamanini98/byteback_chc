package byteback.syntax.scene.encoder.to_chc;

import byteback.syntax.chc.ChcDiagnostics;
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
import soot.jimple.AssignStmt;
import soot.toolkits.graph.BriefUnitGraph;
import soot.toolkits.scalar.SimpleLiveLocals;

/**
 * Decides whether the split array model is sound: every array must be reachable through a
 * single live local at any time. The analysis is syntactic and conservative on purpose:
 * answering "unsafe" for a safe program only rejects it (until the alias-safe map model exists),
 * answering "safe" for an aliasing program would be unsound.
 *
 * Rejected (U10):
 * - an array passed to a call or returned (two methods would see the same array);
 * - "b = a" between array locals when a is still live afterwards (a move is fine);
 * - an entry method with two or more array parameters (the caller may pass the same array twice).
 */
public class OwnershipAnalysis {

	private final ChcDiagnostics diagnostics;

	public OwnershipAnalysis(final ChcDiagnostics diagnostics) {
		this.diagnostics = diagnostics;
	}

	public void analyse(final Selection selection) {
		for (final SootMethod method : selection.procedures()) {
			analyse(method, selection.entries().contains(method));
		}
	}

	/**
	 * One procedure. Liveness (Soot's SimpleLiveLocals on the unit graph) distinguishes a move
	 * "b = a" with a dead afterwards, which javac generates often and is harmless, from a real
	 * copy that would create two references to the same array.
	 */
	private void analyse(final SootMethod method, final boolean isEntry) {
		final Body body = method.getActiveBody();
		final long arrayParameters = method.getParameterTypes().stream().filter((type) -> type instanceof ArrayType)
				.count();

		if (isEntry && arrayParameters > 1) {
			diagnostics.error("U10", "entry method with " + arrayParameters + " array parameters: they may alias",
					method, null, -1);
		}

		final var liveLocals = new SimpleLiveLocals(new BriefUnitGraph(body));
		int index = 0;

		for (final Unit unit : body.getUnits()) {
			if (unit instanceof final CallStmt call) {
				for (final Value argument : call.getInvokeExpr().getArgs()) {
					if (isArray(argument)) {
						diagnostics.error("U10", "array passed to " + call.getInvokeExpr().getMethodRef().getName()
								+ " (aliasing across calls is not supported by the split model)", method, unit, index);
					}
				}
			}

			if (unit instanceof final AssignStmt assign) {
				final Value left = assign.getLeftOp();
				final Value right = Vimp.v().unnest(assign.getRightOp());

				if (left instanceof ReturnRef && isArray(right)) {
					diagnostics.error("U10", "array returned", method, unit, index);
				}

				if (left instanceof Local && right instanceof final Local source && isArray(source)
						&& liveLocals.getLiveLocalsAfter(unit).contains(source)) {
					diagnostics.error("U10", "array copied while both references stay in use (aliasing)", method,
							unit, index);
				}
			}

			index++;
		}
	}

	private static boolean isArray(final Value value) {
		final Type type = Vimp.v().unnest(value).getType();

		return type instanceof ArrayType;
	}

}
