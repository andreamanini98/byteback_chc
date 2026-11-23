package byteback.syntax.chc.smt;

import java.util.List;
import java.util.Set;

/**
 * Immutable SMT expression. Only three shapes exist and there are no binders: the variables of a
 * Horn clause are its free variables, quantified by the printer at the top of the clause.
 *
 * Terms are built through {@link Smt}, which is the only class that knows operator names.
 */
public sealed interface SmtTerm permits SmtTerm.Var, SmtTerm.Lit, SmtTerm.App {

	SmtSort sort();

	/** A variable: a clause variable or a parameter of a define-fun. The name is a legal SMT symbol. */
	record Var(String name, SmtSort sort) implements SmtTerm {
	}

	/** A literal printed verbatim, e.g. "0", "true", "(as heap.null Addr)". */
	record Lit(String text, SmtSort sort) implements SmtTerm {
	}

	/** Application of a function, operator or predicate symbol; the head is printed verbatim. */
	record App(String head, SmtSort sort, List<SmtTerm> args) implements SmtTerm {
		public App {
			args = List.copyOf(args);
		}

	}

	/** Adds all variables occurring in this term to {@code out}, in first-occurrence order. */
	default void collectVars(final Set<Var> out) {
		if (this instanceof final Var var) {
			out.add(var);
		} else if (this instanceof final App app) {
			for (final SmtTerm arg : app.args()) {
				arg.collectVars(out);
			}
		}
	}

	/** The SMT-LIB text of the term, e.g. "(+ i5 1)". */
	default String toSmt() {
		final var builder = new StringBuilder();
		appendTo(builder);
		return builder.toString();
	}

	/**
	 * Appends the SMT-LIB text of the term. Uses a single builder for the whole term, because
	 * clause bodies are large and are printed once per clause (no intermediate strings).
	 * An App without arguments prints as its bare head (a constant symbol).
	 */
	default void appendTo(final StringBuilder builder) {
		if (this instanceof final Var var) {
			builder.append(var.name());
		} else if (this instanceof final Lit lit) {
			builder.append(lit.text());
		} else {
			final App app = (App) this;

			if (app.args().isEmpty()) {
				builder.append(app.head());
				return;
			}

			builder.append('(').append(app.head());

			for (final SmtTerm arg : app.args()) {
				builder.append(' ');
				arg.appendTo(builder);
			}

			builder.append(')');
		}
	}

}
