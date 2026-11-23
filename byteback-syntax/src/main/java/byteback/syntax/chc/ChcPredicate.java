package byteback.syntax.chc;

import java.util.List;

import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;

/**
 * An uninterpreted predicate (a program point or a method summary) with its argument sorts.
 */
public record ChcPredicate(String name, List<SmtSort> argumentSorts) {

	public ChcPredicate {
		argumentSorts = List.copyOf(argumentSorts);
	}

	/**
	 * Builds a well-sorted application. Predicates of one method have long, similar argument lists,
	 * so a wrongly ordered argument is the most likely bug: it is caught here, at translation time.
	 */
	public SmtTerm apply(final List<SmtTerm> args) {
		if (args.size() != argumentSorts.size()) {
			throw new ChcTranslationException("Arity mismatch for " + name + ": expected " + argumentSorts.size()
					+ " arguments, got " + args.size());
		}

		for (int i = 0; i < args.size(); i++) {
			if (!args.get(i).sort().equals(argumentSorts.get(i))) {
				throw new ChcTranslationException("Sort mismatch for " + name + " argument " + i + ": expected "
						+ argumentSorts.get(i) + ", got " + args.get(i).sort() + " (" + args.get(i).toSmt() + ")");
			}
		}

		return new SmtTerm.App(name, SmtSort.BOOL, args);
	}

}
