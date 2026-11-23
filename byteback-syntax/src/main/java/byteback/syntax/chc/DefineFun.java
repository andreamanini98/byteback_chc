package byteback.syntax.chc;

import java.util.List;

import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;

/**
 * A defined SMT function: @Behavior methods, java_div, java_rem.
 *
 * Unlike a predicate, a define-fun is not an unknown for the solver: it is a macro with a fixed
 * body, so encoding pure specification methods this way costs nothing.
 *
 * @param name       the SMT symbol (legal, possibly quoted)
 * @param parameters the formal parameters, in call order
 * @param sort       the result sort
 * @param body       a term over the parameters only (no other free variables)
 * @param comment    printed above the definition, or null
 */
public record DefineFun(String name, List<SmtTerm.Var> parameters, SmtSort sort, SmtTerm body, String comment) {

	public DefineFun {
		parameters = List.copyOf(parameters);
	}

}
