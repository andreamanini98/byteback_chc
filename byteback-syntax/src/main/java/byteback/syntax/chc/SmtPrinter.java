package byteback.syntax.chc;

import java.util.Collection;
import java.util.List;
import java.util.Set;

import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;
import byteback.syntax.printer.Printer;

/**
 * Writes a {@link ChcSystem} as SMT-LIB (HORN logic, Eldarica v2.3 dialect) through the existing
 * {@link Printer}, the counterpart of the Boogie encoders' printing.
 *
 * Output order (each item must be declared before it is used):
 *   1. header comments;
 *   2. (set-logic HORN);
 *   3. declare-heap (defines Heap, Addr, Object and the array object kinds);
 *   4. define-funs (behaviors may take a Heap, so they come after the heap);
 *   5. declare-fun of every predicate;
 *   6. one assert per clause, each preceded by its comment;
 *   7. (check-sat).
 *
 * The printer does no translation: everything it prints already exists as terms in the system.
 */
public class SmtPrinter {

	private static final String INDENT = "  ";

	private final Printer printer;

	public SmtPrinter(final Printer printer) {
		this.printer = printer;
	}

	public void print(final ChcSystem system) {
		for (final String line : system.getHeader()) {
			printer.printLine("; " + line);
		}

		printer.printLine("(set-logic HORN)");
		printer.endLine();

		if (system.getHeap() != null) {
			printer.printLine(system.getHeap().toSmt());
			printer.endLine();
		}

		for (final DefineFun function : system.getFunctions()) {
			if (function.comment() != null) {
				printer.printLine("; " + function.comment());
			}

			printer.printLine("(define-fun " + function.name() + " (" + parameters(function.parameters()) + ") "
					+ function.sort().toSmt());
			printer.printLine(INDENT + function.body().toSmt() + ")");
		}

		if (!system.getFunctions().isEmpty()) {
			printer.endLine();
		}

		for (final ChcPredicate predicate : system.getPredicates()) {
			printer.printLine("(declare-fun " + predicate.name() + " (" + sorts(predicate.argumentSorts()) + ") Bool)");
		}

		printer.endLine();

		for (final ChcClause clause : system.getClauses()) {
			printClause(clause);
		}

		printer.printLine("(check-sat)");
	}

	/**
	 * Prints one clause as
	 *
	 * <pre>
	 * ; comment
	 * (assert (forall ((x1 S1) ... (xn Sn))
	 *   (=> (and
	 *       body_1
	 *       ...
	 *       body_m)
	 *     head)))
	 * </pre>
	 *
	 * The quantified variables are the free variables of the clause (ChcClause.variables()), so
	 * none can be forgotten; "head" is "false" for a goal. Single-conjunct bodies are printed
	 * without "and", clauses without variables without "forall".
	 */
	private void printClause(final ChcClause clause) {
		if (clause.comment() != null) {
			printer.printLine("; " + clause.comment());
		}

		final Set<SmtTerm.Var> variables = clause.variables();
		final String head = clause.isGoal() ? "false" : clause.head().toSmt();
		final var builder = new StringBuilder("(assert ");

		if (!variables.isEmpty()) {
			builder.append("(forall (").append(parameters(variables)).append(")\n").append(INDENT);
		}

		final List<SmtTerm> body = clause.body();

		if (body.isEmpty()) {
			builder.append(head);
		} else if (body.size() == 1) {
			builder.append("(=> ").append(body.get(0).toSmt()).append("\n").append(INDENT).append(INDENT)
					.append(head).append(")");
		} else {
			builder.append("(=> (and");

			for (final SmtTerm term : body) {
				builder.append("\n").append(INDENT).append(INDENT).append(INDENT);
				term.appendTo(builder);
			}

			builder.append(")\n").append(INDENT).append(INDENT).append(head).append(")");
		}

		if (!variables.isEmpty()) {
			builder.append(")");
		}

		builder.append(")");
		printer.printLine(builder.toString());
	}

	/** "(x1 S1) (x2 S2) ...": sorted variable list of a forall or define-fun. */
	private static String parameters(final Collection<SmtTerm.Var> variables) {
		final var builder = new StringBuilder();

		for (final SmtTerm.Var variable : variables) {
			if (builder.length() > 0) {
				builder.append(' ');
			}

			builder.append('(').append(variable.name()).append(' ').append(variable.sort().toSmt()).append(')');
		}

		return builder.toString();
	}

	/** "S1 S2 ...": argument sorts of a declare-fun. */
	private static String sorts(final List<SmtSort> sorts) {
		final var builder = new StringBuilder();

		for (final SmtSort sort : sorts) {
			if (builder.length() > 0) {
				builder.append(' ');
			}

			builder.append(sort.toSmt());
		}

		return builder.toString();
	}

}
