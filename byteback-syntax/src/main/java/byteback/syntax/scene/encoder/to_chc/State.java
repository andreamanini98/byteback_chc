package byteback.syntax.scene.encoder.to_chc;

import java.util.HashMap;
import java.util.List;
import java.util.Map;

import byteback.syntax.chc.ChcPredicate;
import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.smt.SmtTerm;

/**
 * An immutable assignment "state component -> term": the values of the program state at one end
 * of a clause. A rule is built as source = layout.freshState(); target = source.with(...); every
 * component not explicitly changed is copied, which is exactly the frame rule of a statement.
 */
public final class State {

	private final List<StateComponent> order;

	private final Map<StateComponent, SmtTerm> values;

	/**
	 * Only StateLayout.freshState() creates states from scratch; all others derive from one with
	 * with(). The order is the argument order of the method's predicates.
	 */
	State(final List<StateComponent> order, final Map<StateComponent, SmtTerm> values) {
		this.order = order;
		this.values = values;
	}

	public SmtTerm get(final StateComponent component) {
		final SmtTerm value = values.get(component);

		if (value == null) {
			throw new ChcTranslationException("No state component " + component.name());
		}

		return value;
	}

	/**
	 * A copy of this state where one component has a new value (an assignment). The sort is
	 * checked, so assigning e.g. a Bool term to an Int local fails here, not in the solver.
	 */
	public State with(final StateComponent component, final SmtTerm term) {
		if (!values.containsKey(component)) {
			throw new ChcTranslationException("No state component " + component.name());
		}

		if (!component.sort().equals(term.sort())) {
			throw new ChcTranslationException("Sort mismatch when assigning " + component.name() + ": expected "
					+ component.sort() + ", got " + term.sort() + " (" + term.toSmt() + ")");
		}

		final var copy = new HashMap<>(values);
		copy.put(component, term);

		return new State(order, copy);
	}

	/** p(values in layout order) */
	public SmtTerm applyTo(final ChcPredicate predicate) {
		return predicate.apply(order.stream().map(values::get).toList());
	}

}
