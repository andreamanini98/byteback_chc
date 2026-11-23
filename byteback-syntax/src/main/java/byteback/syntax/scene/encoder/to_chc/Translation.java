package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.List;

import byteback.syntax.chc.smt.SmtTerm;

/**
 * Result of translating one Vimp value.
 *
 * @param term        the value as an SMT term
 * @param guards      constraints that define helper variables; always assumed (e.g. the length
 *                    of an array, bound to a fresh variable)
 * @param obligations conditions under which evaluating the Java expression does not fail (null,
 *                    bounds, division by zero, overflow, assertion), in Java evaluation order
 *
 * A unit with translation T produces (see UnitToChcTranslator.emit):
 *   goal j : P_k(s), guards, o_1 ... o_(j-1), not o_j  =>  false
 *   rule   : P_k(s), guards, o_1 ... o_n, branch conditions  =>  successor
 * Each goal assumes the earlier obligations: e.g. the bounds check uses the array length, which
 * is only meaningful once "the array is non-null" holds.
 */
public record Translation(SmtTerm term, List<SmtTerm> guards, List<Obligation> obligations) {

	/** A condition that must hold; the kind is used in the comment of its goal. */
	public record Obligation(SmtTerm condition, String kind) {
	}

	public Translation {
		guards = List.copyOf(guards);
		obligations = List.copyOf(obligations);
	}

	/**
	 * A translation without side conditions. {@code Translation.of(null)} is used for units that
	 * have no value of their own (goto, identity, ...) and as the neutral element of combine().
	 */
	public static Translation of(final SmtTerm term) {
		return new Translation(term, List.of(), List.of());
	}

	/** A new term whose guards and obligations are those of the parts, concatenated in order. */
	public static Translation combine(final SmtTerm term, final Translation... parts) {
		return combine(term, List.of(parts));
	}

	public static Translation combine(final SmtTerm term, final List<Translation> parts) {
		final var guards = new ArrayList<SmtTerm>();
		final var obligations = new ArrayList<Obligation>();

		for (final Translation part : parts) {
			guards.addAll(part.guards());
			obligations.addAll(part.obligations());
		}

		return new Translation(term, guards, obligations);
	}

	/** Same side conditions, different term (e.g. after a sort coercion). */
	public Translation withTerm(final SmtTerm newTerm) {
		return new Translation(newTerm, guards, obligations);
	}

	/** Adds a constraint that is always assumed (it only defines helper variables). */
	public Translation withGuard(final SmtTerm guard) {
		final var newGuards = new ArrayList<>(guards);
		newGuards.add(guard);

		return new Translation(term, newGuards, obligations);
	}

	/** Appends a safety check: it becomes a goal "not condition", checked after the earlier ones. */
	public Translation withObligation(final SmtTerm condition, final String kind) {
		final var newObligations = new ArrayList<>(obligations);
		newObligations.add(new Obligation(condition, kind));

		return new Translation(term, guards, newObligations);
	}

}
