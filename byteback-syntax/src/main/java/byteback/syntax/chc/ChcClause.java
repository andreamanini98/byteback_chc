package byteback.syntax.chc;

import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;

import byteback.syntax.chc.smt.SmtTerm;

/**
 * One Horn clause: a conjunction of body terms and a head, or "false" for a goal (query).
 *
 * Convention: the first body term is the predicate application of the source program point (if
 * any), the others are constraints. The clause variables are not stored: they are the free
 * variables of the terms, so a variable can never be missing from the printed forall.
 */
public record ChcClause(List<SmtTerm> body, SmtTerm head, String comment) {

	public ChcClause {
		body = List.copyOf(body);
	}

	/**
	 * A rule "body => head": a fact if the body has no predicate application (e.g. the entry of
	 * an entry method), otherwise a transition between program points.
	 */
	public static ChcClause rule(final List<SmtTerm> body, final SmtTerm head, final String comment) {
		return new ChcClause(body, head, comment);
	}

	/**
	 * A goal (query) "body => false": the body describes an error state, e.g. "at unit k the array
	 * is null". The system is unsat iff some goal's body is reachable.
	 */
	public static ChcClause goal(final List<SmtTerm> body, final String comment) {
		return new ChcClause(body, null, comment);
	}

	public boolean isGoal() {
		return head == null;
	}

	/** The free variables, universally quantified by the printer. */
	public Set<SmtTerm.Var> variables() {
		final var variables = new LinkedHashSet<SmtTerm.Var>();
		body.forEach((term) -> term.collectVars(variables));

		if (head != null) {
			head.collectVars(variables);
		}

		return variables;
	}

}
