package byteback.syntax.scene.encoder.to_chc;

import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;

/**
 * Helper variables of the clauses of one unit (array lengths, call results): "%n0", "%r1", ...
 * The '%' prefix keeps them distinct from locals.
 */
public class FreshVars {

	private int counter = 0;

	public SmtTerm.Var var(final String hint, final SmtSort sort) {
		return new SmtTerm.Var(ChcNames.system(hint + counter++), sort);
	}

}
