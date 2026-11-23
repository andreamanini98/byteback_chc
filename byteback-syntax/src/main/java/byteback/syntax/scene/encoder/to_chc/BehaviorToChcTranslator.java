package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;

import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.DefineFun;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;
import byteback.syntax.scene.type.HeapType;
import byteback.syntax.scene.type.declaration.member.method.analysis.ParameterLocalFinder;
import soot.Local;
import soot.SootMethod;
import soot.Unit;
import soot.Value;
import soot.jimple.ReturnStmt;

/**
 * Translates a @Behavior method into a define-fun. Behaviors are pure functions (their body is a
 * single return of a formula, after ByteBack's transformations), so a definition is exact and
 * costs the solver nothing - as in the reference encoding.
 *
 * Parameters are the input locals in ByteBack's order (heap first, then the method parameters),
 * so calls translated by ValueToChcTranslator pass the arguments of the Vimp CallExpr unchanged.
 * Specifications are interpreted over mathematical integers, and their obligations (e.g. division
 * by zero) are not checked, as in ByteBack's Boogie encoding of specifications.
 */
public class BehaviorToChcTranslator {

	private final ChcContext context;

	public BehaviorToChcTranslator(final ChcContext context) {
		this.context = context;
	}

	/**
	 * Adds the define-fun of a behavior, e.g. for positive_arguments(int a, int b):
	 * <pre>
	 * (define-fun |ByteBackExample.positive_arguments#boolean#int#int#| ((r1 Heap) (i0 Int) (i1 Int)) Bool
	 *   (and (>= i0 0) (>= i1 0)))
	 * </pre>
	 * The behaviors it calls must have been translated before (Selection orders them).
	 */
	public void translate(final SootMethod behavior) {
		final List<Local> inputs = ParameterLocalFinder.v().findInputLocals(behavior);
		final var parameters = new ArrayList<SmtTerm.Var>();
		final var bound = new HashMap<Local, SmtTerm>();
		SmtTerm heap = null;

		for (final Local input : inputs) {
			final boolean isHeap = input.getType() instanceof HeapType;
			final SmtSort sort = isHeap ? SmtSort.HEAP : ChcTypes.sortOf(input.getType());
			final var parameter = new SmtTerm.Var(ChcNames.local(input.getName()), sort);
			parameters.add(parameter);
			bound.put(input, parameter);

			if (isHeap) {
				heap = parameter;
			}
		}

		final ValueToChcTranslator values = ValueToChcTranslator.forBehavior(context, bound, heap);
		final SmtSort sort = ChcTypes.sortOf(behavior.getReturnType());
		final Translation body = values.coerce(values.translate(returnedValue(behavior)), sort);

		if (!body.guards().isEmpty()) {
			throw new ChcTranslationException("Behavior " + behavior.getSignature() + " needs helper variables");
		}

		final var function = new DefineFun(ChcNames.behavior(behavior), parameters, sort, body.term(),
				"@Behavior " + behavior.getSignature());
		context.system().addFunction(function);
		context.addBehavior(behavior, function);
	}

	/** The formula of a behavior: the operand of its (single) return statement. */
	static Value returnedValue(final SootMethod behavior) {
		for (final Unit unit : behavior.getActiveBody().getUnits()) {
			if (unit instanceof final ReturnStmt returnStmt) {
				return returnStmt.getOp();
			}
		}

		throw new ChcTranslationException("Behavior without return statement: " + behavior.getSignature());
	}

}
