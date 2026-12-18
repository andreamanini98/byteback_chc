package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.List;

import byteback.syntax.chc.ChcPredicate;
import byteback.syntax.chc.ChcSystem;
import byteback.syntax.chc.smt.SmtSort;
import soot.SootMethod;
import soot.Type;
import soot.VoidType;

/**
 * The entry and exit predicates of a procedure, through which calls are encoded:
 *
 *   entry_m([this,] p_1 .. p_n, G)                       the states in which m is called
 *   exit_m([this,] p_1 .. p_n, G_in, [ret,] thr, G_out)  input/output relation of m
 *
 * G are the global components (the heap, and the contents maps of the map array model). The exit
 * predicate also records the globals at entry, so that a caller can connect the callee's result
 * to the state at the call. Instance methods take their receiver as first input, as in the Vimp
 * call "m r0 a b" (CallStmtTransformer puts the receiver first).
 *
 * Summaries are used for calls to recursive methods (and for every call with --no-chc-inline);
 * calls to non-recursive methods are inlined instead (UnitToChcTranslator.translateInlinedCall).
 * Entry methods always have their summary (their "entry (entry method)" fact starts there).
 */
public record MethodSummary(SootMethod method, ChcPredicate entry, ChcPredicate exit, List<SmtSort> parameterSorts,
		SmtSort returnSort) {

	/**
	 * Declares the two summary predicates of a procedure. Done for all procedures before any body
	 * is translated, because a call site needs the callee's predicates (also for recursion).
	 */
	public static MethodSummary declare(final SootMethod method, final GlobalLayout global, final ChcSystem system) {
		final var parameterSorts = new ArrayList<SmtSort>();

		if (!method.isStatic()) {
			parameterSorts.add(SmtSort.ADDR);
		}

		for (final Type type : method.getParameterTypes()) {
			parameterSorts.add(ChcTypes.sortOf(type));
		}

		final List<SmtSort> globalSorts = global.components().stream().map(StateComponent::sort).toList();
		final SmtSort returnSort = method.getReturnType() == VoidType.v() ? null
				: ChcTypes.sortOf(method.getReturnType());

		final var entrySorts = new ArrayList<>(parameterSorts);
		entrySorts.addAll(globalSorts);

		final var exitSorts = new ArrayList<>(parameterSorts);
		exitSorts.addAll(globalSorts);

		if (returnSort != null) {
			exitSorts.add(returnSort);
		}

		exitSorts.add(SmtSort.BOOL);
		exitSorts.addAll(globalSorts);

		final ChcPredicate entry = system.addPredicate(new ChcPredicate(ChcNames.entryPredicate(method), entrySorts));
		final ChcPredicate exit = system.addPredicate(new ChcPredicate(ChcNames.exitPredicate(method), exitSorts));

		return new MethodSummary(method, entry, exit, List.copyOf(parameterSorts), returnSort);
	}

	/** True for an instance method: the first input is the receiver. */
	public boolean hasReceiver() {
		return !method.isStatic();
	}

	public boolean hasReturnValue() {
		return returnSort != null;
	}

}
