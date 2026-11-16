package byteback.syntax.scene.type.declaration.member.method.body.transformer;

import byteback.common.function.Lazy;
import byteback.syntax.scene.type.declaration.member.method.body.Vimp;
import byteback.syntax.scene.type.declaration.member.method.body.unit.AssertStmt;
import byteback.syntax.scene.type.declaration.member.method.body.unit.InvariantStmt;
import byteback.syntax.scene.type.declaration.member.method.body.value.AggregateExpr;
import byteback.syntax.scene.type.declaration.member.method.body.unit.iterator.LoopCollectingIterator;
import byteback.syntax.transformer.TransformationException;
import soot.*;
import soot.jimple.IfStmt;
import soot.jimple.Jimple;
import soot.jimple.Stmt;
import soot.jimple.toolkits.annotation.logic.Loop;
import soot.jimple.toolkits.annotation.logic.LoopFinder;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Supplier;

/**
 * Expands loop invariants into a set of assertions and assumptions. The
 * criteria used is as follows:
 * <p>
 * ``` java
 * HEAD:
 * ...
 * invariant e;
 * ...
 * if (c) goto EXIT;
 * ...
 * goto HEAD;
 * ...
 * EXIT:
 * ...
 * ```
 * <p>
 * is transformed into:
 * <p>
 * ``` java
 * assert e;
 * HEAD:
 * assume e;
 * ...
 * assert e;
 * if (c) goto EXIT;
 * ...
 * assert e;
 * goto HEAD;
 * ...
 * EXIT:
 * assume e
 * ...
 * ```
 *
 * @author paganma
 */
public class InvariantExpander extends BodyTransformer {

	private static final Lazy<InvariantExpander> INSTANCE = Lazy.from(InvariantExpander::new);

	private InvariantExpander() {
	}

	public static InvariantExpander v() {
		return INSTANCE.get();
	}

	@Override
	public void transformBody(final Body body) {
		final PatchingChain<Unit> units = body.getUnits();
		final var loopFinder = new LoopFinder();
		final var unitIterator = new LoopCollectingIterator(units, loopFinder.getLoops(body));
		final var exitJumps = new HashMap<Unit, Map<Unit, List<Unit>>>();

		while (unitIterator.hasNext()) {
			final Unit unit = unitIterator.next();

			if (unit instanceof final InvariantStmt invariantUnit) {
				final Value condition = invariantUnit.getCondition();
				final Loop loop = unitIterator.getActiveLoops().peek();

				if (loop == null) {
					throw new TransformationException(
							"Unable to expand an `invariant` that is not in a loop.",
							unit);
				}

				// TODO: non so se quanto detto qui sotto è vero oppure no.
				// This transformer copies `condition` verbatim to several other control-flow
				// points (the loop head, the back-jump, each exit) without re-deriving it -
				// which is only sound if `condition` is a fully self-contained expression. A
				// bare Local that is NOT an AggregateExpr is the telltale sign that
				// SpecificationExprFolder was unable to inline it (e.g. because the condition
				// was written with a native comparison operator such as `==`/`<`, which always
				// compiles to a multi-definition boolean-valued local via a branch, rather than
				// a single-definition, foldable expression). AggregateExpr also implements
				// Local (so folded expressions can drop into any Local-typed slot without
				// breaking Jimple's three-address form - see AggregateExpr's own Javadoc), so
				// it must be excluded here: it represents a successfully folded, self-contained
				// expression and is exactly what's safe to duplicate. Copying a genuinely
				// unfolded local elsewhere would silently produce an unprovable (or worse,
				// meaninglessly-passing) invariant instead of the one actually written, so
				// refuse instead of doing that silently.
				if (condition instanceof Local && !(condition instanceof AggregateExpr)) {
					throw new TransformationException(
							"Unable to expand an `invariant` whose condition could not be fully "
									+ "inlined into a self-contained expression. This usually happens "
									+ "when the condition is written with a native Java comparison "
									+ "operator (e.g. `a == b`, `a < b`) instead of the corresponding "
									+ "byteback.specification.Operators method (`eq(a, b)`, `lt(a, b)`, "
									+ "...) - only the latter compiles to a single, foldable expression "
									+ "this transformer can safely duplicate across the loop's control-flow "
									+ "points.",
							unit);
				}

				final Supplier<AssertStmt> assertionSupplier = () -> {
					final AssertStmt assertionUnit = Vimp.v().newAssertStmt(condition);
					assertionUnit.addAllTagsOf(invariantUnit);

					return assertionUnit;
				};
				final Unit loopHead = loop.getHead();
				units.insertBefore(assertionSupplier.get(), loopHead);

				if (loop.getHead() instanceof IfStmt) {
					units.insertAfter(assertionSupplier.get(), loopHead);
				}

				final Unit backJumpUnit = loop.getBackJumpStmt();
				units.insertBefore(assertionSupplier.get(), backJumpUnit);
				for (final Stmt exit : loop.getLoopExits()) {
					for (final Unit exitTarget : loop.targetsOfLoopExit(exit)) {
						for (final Unit exitJump : splitExitEdge(units, exitJumps, exit, exitTarget)) {
							units.insertBefore(assertionSupplier.get(), exitJump);
						}
					}
				}

				units.remove(invariantUnit);
			}
		}
	}

	/**
	 * Splits the control-flow edge from the loop exit {@code exit} to {@code target}
	 * by routing it through a dedicated {@code goto target}, so that assertions
	 * inserted before the returned jumps are checked only along that edge.
	 * Inserting directly before {@code target} would instead redirect every jump
	 * to it, including jumps that do not come from the loop (e.g., other throwing
	 * statements reaching the same exception handler).
	 * <p>
	 * Only edges realized by an explicit branch or by fall-through are split.
	 * Exceptional control flow has already been made explicit at this stage, so
	 * the remaining implicit trap edges of Soot's exceptional unit graph do not
	 * correspond to any path of the encoded program.
	 * <p>
	 * The split is computed once per edge and shared by all the invariants of the
	 * loops that the edge exits.
	 */
	private static List<Unit> splitExitEdge(final PatchingChain<Unit> units,
			final Map<Unit, Map<Unit, List<Unit>>> exitJumps, final Unit exit, final Unit target) {
		return exitJumps.computeIfAbsent(exit, (key) -> new HashMap<>()).computeIfAbsent(target, (key) -> {
			final var jumps = new ArrayList<Unit>();
			final var branchBoxes = new ArrayList<UnitBox>();

			for (final UnitBox unitBox : exit.getUnitBoxes()) {
				if (unitBox.getUnit() == target) {
					branchBoxes.add(unitBox);
				}
			}

			if (!branchBoxes.isEmpty()) {
				final Unit branchJump = Jimple.v().newGotoStmt(target);
				units.addLast(branchJump);

				for (final UnitBox unitBox : branchBoxes) {
					unitBox.setUnit(branchJump);
				}

				jumps.add(branchJump);
			}

			if (exit.fallsThrough() && units.getSuccOf(exit) == target) {
				final Unit fallThroughJump = Jimple.v().newGotoStmt(target);
				units.insertAfter(fallThroughJump, exit);
				jumps.add(fallThroughJump);
			}

			return jumps;
		});
	}

}
