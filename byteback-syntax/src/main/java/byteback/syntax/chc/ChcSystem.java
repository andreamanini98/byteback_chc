package byteback.syntax.chc;

import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import byteback.syntax.chc.smt.SmtTerm;

/**
 * The complete CHC output, in insertion order: header comments, heap declaration, defined
 * functions, predicates and clauses. Created by the encoder, filled by the translators, written
 * by {@link SmtPrinter}.
 */
public class ChcSystem {

	private final List<String> header = new ArrayList<>();

	private HeapDeclaration heap;

	private final Map<String, DefineFun> functions = new LinkedHashMap<>();

	private final Map<String, ChcPredicate> predicates = new LinkedHashMap<>();

	private final List<ChcClause> clauses = new ArrayList<>();

	/** A line of the header, printed as an SMT comment at the top of the file. */
	public void addHeader(final String line) {
		header.add(line);
	}

	/** The single declare-heap command (one per file; all object kinds must be known first). */
	public void setHeap(final HeapDeclaration heap) {
		this.heap = heap;
	}

	/** Adds a function; adding the same name again is ignored (e.g. java_div used twice). */
	public void addFunction(final DefineFun function) {
		functions.putIfAbsent(function.name(), function);
	}

	public boolean hasFunction(final String name) {
		return functions.containsKey(name);
	}

	/**
	 * Declares a predicate and returns it. Declaring the same predicate twice is allowed (it is
	 * idempotent); the same name with different sorts is a translator bug.
	 */
	public ChcPredicate addPredicate(final ChcPredicate predicate) {
		final ChcPredicate existing = predicates.putIfAbsent(predicate.name(), predicate);

		if (existing != null && !existing.equals(predicate)) {
			throw new ChcTranslationException("Predicate " + predicate.name() + " declared twice with different sorts");
		}

		return predicate;
	}

	/** Adds a clause; the predicate in its head (if any) must have been declared. */
	public void addClause(final ChcClause clause) {
		if (clause.head() instanceof final SmtTerm.App head && !predicates.containsKey(head.head())) {
			throw new ChcTranslationException("Clause head uses undeclared predicate " + head.head());
		}

		clauses.add(clause);
	}

	public List<String> getHeader() {
		return header;
	}

	public HeapDeclaration getHeap() {
		return heap;
	}

	public Collection<DefineFun> getFunctions() {
		return functions.values();
	}

	public Collection<ChcPredicate> getPredicates() {
		return predicates.values();
	}

	public List<ChcClause> getClauses() {
		return clauses;
	}

	/** Number of goal clauses, i.e. of safety checks (reported by the CLI). */
	public long getGoalCount() {
		return clauses.stream().filter(ChcClause::isGoal).count();
	}

}
