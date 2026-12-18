package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.List;

import byteback.syntax.chc.ChcClause;
import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtTerm;
import soot.SootMethod;
import soot.Type;
import soot.Unit;

/**
 * Translates one procedure: builds its StateLayout (one predicate per unit), the entry clauses,
 * then every unit through UnitToChcTranslator.
 *
 * Entry clauses:
 * - every procedure:   entry_m([this,] p, G), pre(p)  =>  P_0(s)    (called with these arguments)
 * - entry methods (static) also get a fact (no caller): pre(p), range(p), reference parameters
 *   are null or values of their type (arrays of their type, objects of a subclass)  =>  P_0(s),
 *   starting from an arbitrary heap (and arbitrary contents maps with the map array model).
 * In P_0: inputs = [this,] p, G_in = G (globals at entry), thr = false; locals are unconstrained
 * (the JVM verifier guarantees every local is written before it is read).
 */
public class MethodToChcTranslator {

	private final ChcContext context;

	public MethodToChcTranslator(final ChcContext context) {
		this.context = context;
	}

	/**
	 * Declares the per-unit predicates of a method translated on its own (with a summary: entry
	 * methods and callees reached through summaries) and adds its entry clauses and unit clauses.
	 */
	public void translate(final MethodSummary summary) {
		final SootMethod method = summary.method();
		final var layout = new StateLayout(method, context.global(), context.arrays(), context.system());
		final List<Unit> units = new ArrayList<>(method.getActiveBody().getUnits());

		if (units.isEmpty()) {
			return;
		}

		// The state at the first unit: no exception yet, and the globals at entry (%h_in) equal
		// the current globals (%h). Everything else is a clause variable.
		final State source = layout.freshState();
		State initial = source.with(layout.thrown(), Smt.FALSE);

		for (int i = 0; i < layout.global().components().size(); i++) {
			initial = initial.with(layout.global().inComponents().get(i),
					source.get(layout.global().components().get(i)));
		}

		// The method's own preconditions are assumed at its start: they were checked at every call
		// site (goals "precondition of m"), and for entry methods they restrict the inputs.
		final SmtTerm start = initial.applyTo(layout.predicateOf(units.get(0)));
		final List<SmtTerm> parameters = layout.inputs().stream().map(source::get).toList();
		final ValueToChcTranslator contract = ValueToChcTranslator.forContract(context, method, parameters, null,
				source.get(layout.heap()), null, new FreshVars());
		final Translation preconditions = ContractTranslator.asObligations(ContractTranslator.preconditions(method),
				contract, "precondition");
		final List<SmtTerm> assumed = new ArrayList<>(preconditions.guards());
		preconditions.obligations().forEach((obligation) -> assumed.add(obligation.condition()));

		// Called: the arguments and globals come from the caller (entry predicate).
		final var entryArguments = new ArrayList<>(parameters);
		layout.global().components().forEach((component) -> entryArguments.add(source.get(component)));
		final var calledBody = new ArrayList<SmtTerm>();
		calledBody.add(summary.entry().apply(entryArguments));
		calledBody.addAll(assumed);
		context.system().addClause(ChcClause.rule(calledBody, start, name(layout) + ": entry (called)"));

		// Entry method: arbitrary inputs satisfying the preconditions.
		if (context.selection().entries().contains(method)) {
			final var factBody = new ArrayList<>(assumed);

			// Facts that hold for any Java caller: integer arguments are in the range of their type
			// (checked/wrap modes), reference arguments are null or values of their declared type
			// (the Java type fact of HeapTypes: arrays of that type, objects of a subclass).
			for (int i = 0; i < method.getParameterCount(); i++) {
				final Type type = method.getParameterType(i);
				final SmtTerm parameter = source.get(layout.parameter(i));
				factBody.add(context.ints().range(type, parameter));
				factBody.add(context.heapTypes().typeFact(type, parameter, source.get(layout.heap())));
			}

			context.system().addClause(ChcClause.rule(factBody.stream().filter((t) -> !t.equals(Smt.TRUE)).toList(),
					start, name(layout) + ": entry (entry method, arbitrary inputs and heap)"));
		}

		// One rule group per Vimp unit, in body order.
		final var unitTranslator = new UnitToChcTranslator(context, layout, summary, null);

		for (final Unit unit : units) {
			unitTranslator.translate(unit);
		}
	}

	/**
	 * Adds the unit clauses of a copy of a method inlined at a call site. There are no entry
	 * clauses: the call site's rule leads directly to the copy's first predicate, and the copy's
	 * yield leads back to the caller (UnitToChcTranslator.translateInlinedCall).
	 */
	public void translateInlined(final StateLayout layout, final UnitToChcTranslator.InlineSite site) {
		final var unitTranslator = new UnitToChcTranslator(context, layout, null, site);

		for (final Unit unit : layout.method().getActiveBody().getUnits()) {
			unitTranslator.translate(unit);
		}
	}

	/** "Class.m" or "Class.m[copy]": the method name used in the comments of the clauses. */
	static String name(final StateLayout layout) {
		final SootMethod method = layout.method();
		final String copy = layout.copy().isEmpty() ? "" : "[" + layout.copy() + "]";

		return method.getDeclaringClass().getShortName() + "." + method.getName() + copy;
	}

}
