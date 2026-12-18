package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import byteback.syntax.chc.ChcDiagnostics;
import byteback.syntax.chc.ChcOptions;
import byteback.syntax.scene.type.declaration.member.method.body.unit.CallStmt;
import byteback.syntax.scene.type.declaration.member.method.body.value.CallExpr;
import byteback.syntax.scene.type.declaration.member.method.reference.ExternalRef;
import byteback.syntax.scene.type.declaration.member.method.tag.BehaviorTagMarker;
import byteback.syntax.scene.type.declaration.member.method.tag.PostconditionsTagAccessor;
import byteback.syntax.scene.type.declaration.member.method.tag.PreconditionsTagAccessor;
import byteback.syntax.scene.type.declaration.member.method.tag.PreludeTagAccessor;
import soot.Scene;
import soot.SootClass;
import soot.SootMethod;
import soot.Unit;
import soot.ValueBox;

/**
 * Decides what is encoded; first step of SceneToChcEncoder.encode(). A CHC system must be closed,
 * so only the entry methods and what they reach are encoded (not every class of the scene, as the
 * Boogie encoder does), which also keeps the system small.
 *
 * The result is a Selection with three lists:
 * <pre>
 *   entries     methods verification starts from        -> a starting fact (arbitrary heap and inputs)
 *   procedures  entries + every method they call,       -> per-unit predicates + entry_m / exit_m
 *               directly or indirectly                     summaries
 *   behaviors   the @Behavior methods used in code or   -> define-funs
 *               contracts, ordered callees-first
 * </pre>
 *
 * A worklist over the call graph starting at the entry methods collects the procedures (recursion
 * is handled by the visited set; it simply makes the summary predicates recursive), and the
 * behaviors used by their bodies and contracts.
 *
 * Not done here: whether the constructs are supported (ChcSupportChecker, next step) and whether
 * arrays may alias (OwnershipAnalysis). Only the bodies of the -c classes are visible, so a callee
 * in another class has no body: it is skipped here and reported by the checker (U04, with an
 * "add -c" hint).
 */
public class ChcMethodSelector {

	private final ChcOptions options;

	private final ChcDiagnostics diagnostics;

	public ChcMethodSelector(final ChcOptions options, final ChcDiagnostics diagnostics) {
		this.options = options;
		this.diagnostics = diagnostics;
	}

	/**
	 * The selection for the classes and entry names of the options. Behaviors are never entries
	 * (they are specifications, not code to run). A missing entry method is an error (U11).
	 */
	public Selection select(final Scene scene) {
		// 1. Entry methods: static methods of the -c classes whose name is in --chc-entry (default
		//    "main"), with a body, and not behaviors. The match is by name only, so every overload
		//    called "main" is an entry. Instance methods are not entries (there would be no object
		//    to call them on); they are encoded when reached through calls.
		final var entries = new ArrayList<SootMethod>();

		for (final String className : options.userClasses()) {
			final SootClass sootClass = scene.getSootClass(className);

			for (final SootMethod method : sootClass.getMethods()) {
				if (options.entryMethods().contains(method.getName()) && method.isStatic() && method.hasActiveBody()
						&& !BehaviorTagMarker.v().hasTag(method)) {
					entries.add(method);
				}
			}
		}

		if (entries.isEmpty()) {
			diagnostics.error("U11", "no entry method named " + options.entryMethods() + " with a body in "
					+ options.userClasses(), null, null, -1);
		}

		// 2. Worklist over procedural calls (CallStmt), starting from the entries. A callee is added
		//    if it has a body, is not a behavior, and has not been seen yet. The LinkedHashSets act as
		//    the visited set (a recursive method is added once, so recursion terminates) and keep
		//    the discovery order, so the output is deterministic (e.g. main, D4.k, C4.h, B4.g, A4.f).
		//    Calls to ByteBack helpers (ExternalRef: unbox, store.read, ...) are not methods: skipped.
		final var procedures = new LinkedHashSet<SootMethod>(entries);
		final var behaviors = new LinkedHashSet<SootMethod>();
		final var work = new ArrayDeque<SootMethod>(entries);
		final var calls = new HashMap<SootMethod, Set<SootMethod>>();

		while (!work.isEmpty()) {
			final SootMethod method = work.pop();

			for (final Unit unit : method.getActiveBody().getUnits()) {
				if (unit instanceof final CallStmt call && !(call.getInvokeExpr().getMethodRef() instanceof ExternalRef)) {
					final SootMethod callee = call.getInvokeExpr().getMethod();
					calls.computeIfAbsent(method, (key) -> new HashSet<>()).add(callee);

					// A callee without body is reported by the support checker (U04), except
					// java.lang.Object.<init>(), a no-op (UnitToChcTranslator). Instance methods
					// (constructors <init> included) are procedures like static ones.
					if (callee.hasActiveBody() && !BehaviorTagMarker.v().hasTag(callee) && procedures.add(callee)) {
						work.add(callee);
					}
				}

				// 3a. Behaviors called by any value used in the unit (assertions, conditions, ...).
				collectBehaviors(unit.getUseBoxes(), behaviors);
			}

			// 3b. Behaviors used by the pre- and postconditions of the method.
			PreconditionsTagAccessor.v().get(method).ifPresent((tag) -> collectBehaviors(tag.getUseBoxes(), behaviors));
			PostconditionsTagAccessor.v().get(method).ifPresent((tag) -> collectBehaviors(tag.getUseBoxes(), behaviors));
		}

		return new Selection(entries, List.copyOf(procedures), sortByDependency(behaviors),
				recursive(procedures, calls));
	}

	/**
	 * 4. The procedures that can reach themselves through calls (directly or through a cycle of
	 * calls). They keep a single shared summary; every other procedure can be copied per call
	 * site (MethodSummary), which always terminates because the remaining call graph is acyclic.
	 */
	private static Set<SootMethod> recursive(final Set<SootMethod> procedures,
			final Map<SootMethod, Set<SootMethod>> calls) {
		final var result = new HashSet<SootMethod>();

		for (final SootMethod start : procedures) {
			final var seen = new HashSet<SootMethod>();
			final var work = new ArrayDeque<>(calls.getOrDefault(start, Set.of()));

			while (!work.isEmpty()) {
				final SootMethod next = work.pop();

				if (next.equals(start)) {
					result.add(start);
					break;
				}

				if (seen.add(next)) {
					work.addAll(calls.getOrDefault(next, Set.of()));
				}
			}
		}

		return result;
	}

	/**
	 * The behavior called by the value in the box, or null. BBLib operators (@Prelude, e.g. gte)
	 * are tagged as behaviors too, but are mapped to SMT operators and need no definition.
	 */
	private static SootMethod behaviorOf(final ValueBox box) {
		if (box.getValue() instanceof final CallExpr call && !(call.getMethodRef() instanceof ExternalRef)) {
			final SootMethod method = call.getMethod();

			if (BehaviorTagMarker.v().hasTag(method) && !PreludeTagAccessor.v().hasTag(method)) {
				return method;
			}
		}

		return null;
	}

	/** Adds the behaviors called in the boxes, and transitively those called by their bodies. */
	private void collectBehaviors(final List<ValueBox> boxes, final Set<SootMethod> out) {
		for (final ValueBox box : boxes) {
			final SootMethod behavior = behaviorOf(box);

			if (behavior != null && behavior.hasActiveBody() && out.add(behavior)) {
				for (final Unit unit : behavior.getActiveBody().getUnits()) {
					collectBehaviors(unit.getUseBoxes(), out);
				}
			}
		}
	}

	/**
	 * Orders the behaviors callees-first: a define-fun may only use functions defined before it.
	 * Depth-first post-order over "behavior b calls behavior c"; a cycle is an error (U12).
	 */
	private List<SootMethod> sortByDependency(final Set<SootMethod> behaviors) {
		final var sorted = new ArrayList<SootMethod>();
		final var done = new HashSet<SootMethod>();
		final var active = new HashSet<SootMethod>();

		for (final SootMethod behavior : behaviors) {
			visit(behavior, sorted, done, active);
		}

		return sorted;
	}

	/**
	 * Depth-first visit: a behavior is appended after all behaviors it calls. "active" holds the
	 * behaviors on the current DFS path; meeting one again means a cycle (a define-fun cannot be
	 * recursive in SMT-LIB). "done" holds the behaviors already emitted, so each appears once.
	 */
	private void visit(final SootMethod behavior, final List<SootMethod> sorted, final Set<SootMethod> done,
			final Set<SootMethod> active) {
		if (done.contains(behavior)) {
			return;
		}

		if (!active.add(behavior)) {
			diagnostics.error("U12", "recursive behavior " + behavior.getName(), behavior, null, -1);
			return;
		}

		for (final Unit unit : behavior.getActiveBody().getUnits()) {
			for (final ValueBox box : unit.getUseBoxes()) {
				final SootMethod callee = behaviorOf(box);

				if (callee != null && callee.hasActiveBody()) {
					visit(callee, sorted, done, active);
				}
			}
		}

		active.remove(behavior);
		done.add(behavior);
		sorted.add(behavior);
	}

}
