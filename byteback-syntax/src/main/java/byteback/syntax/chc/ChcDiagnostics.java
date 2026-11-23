package byteback.syntax.chc;

import java.io.PrintStream;
import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;

import soot.SootMethod;
import soot.Unit;

/**
 * Collects all errors and warnings, so that every unsupported construct is reported in one run.
 */
public class ChcDiagnostics {

	private final List<ChcDiagnostic> items = new ArrayList<>();

	/**
	 * Records an error: the program cannot be encoded. Errors do not stop the analysis, so that
	 * every problem is reported in one run; the encoder stops before translating if any exists.
	 *
	 * @param method    the method the problem is in, or null
	 * @param unit      the Vimp unit, or null for method-level problems
	 * @param unitIndex the index of the unit in its body (same numbering as the predicates), or -1
	 */
	public void error(final String code, final String message, final SootMethod method, final Unit unit,
			final int unitIndex) {
		add(new ChcDiagnostic(ChcDiagnostic.Severity.ERROR, code, message, method, unit, unitIndex));
	}

	/** Records a warning: the encoding is produced, but the user should know about a choice. */
	public void warning(final String code, final String message, final SootMethod method, final Unit unit,
			final int unitIndex) {
		add(new ChcDiagnostic(ChcDiagnostic.Severity.WARNING, code, message, method, unit, unitIndex));
	}

	private void add(final ChcDiagnostic diagnostic) {
		// The same construct reached through two paths (e.g. a sub-expression checked twice) is
		// reported once.
		if (!items.contains(diagnostic)) {
			items.add(diagnostic);
		}
	}

	public boolean hasErrors() {
		return items.stream().anyMatch((item) -> item.severity() == ChcDiagnostic.Severity.ERROR);
	}

	public List<ChcDiagnostic> getItems() {
		return items;
	}

	/** Prints every diagnostic (duplicates once) followed by a summary line. */
	public void printTo(final PrintStream out) {
		if (items.isEmpty()) {
			return;
		}

		final var printed = new LinkedHashSet<String>();

		for (final ChcDiagnostic item : items) {
			if (printed.add(item.format())) {
				out.println(item.format());
			}
		}

		final long errors = items.stream().filter((item) -> item.severity() == ChcDiagnostic.Severity.ERROR).count();
		out.println("CHC backend: " + errors + " error(s), " + (items.size() - errors) + " warning(s)");
	}

}
