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
 * - every procedure:   entry_m(p, G), pre(p)  =>  P_0(s)    (called with these arguments)
 * - entry methods also get a fact (no caller): pre(p), range(p), array parameters are null or
 *   arrays of their type  =>  P_0(s), starting from an arbitrary heap.
 * In P_0: parameters = p, G_in = G (globals at entry), thr = false; locals are unconstrained
 * (the JVM verifier guarantees every local is written before it is read).
 */
public class MethodToChcTranslator {

	private final ChcContext context;

	public MethodToChcTranslator(final ChcContext context) {
		this.context = context;
	}

	/** Declares the method's per-unit predicates and adds its entry clauses and unit clauses. */
	public void translate(final SootMethod method) {
		final var layout = new StateLayout(method, context.global(), context.arrays(), context.system());
		final MethodSummary summary = context.summary(method);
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
		final List<SmtTerm> parameters = layout.parameters().stream().map(source::get).toList();
		final ValueToChcTranslator contract = ValueToChcTranslator.forContract(context, parameters, null,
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
		context.system().addClause(ChcClause.rule(calledBody, start, name(method) + ": entry (called)"));

		// Entry method: arbitrary inputs satisfying the preconditions.
		if (context.selection().entries().contains(method)) {
			final var factBody = new ArrayList<>(assumed);

			// Facts that hold for any Java caller: integer arguments are in the range of their type
			// (checked/wrap modes), array arguments are null or arrays of their declared type.
			for (int i = 0; i < method.getParameterCount(); i++) {
				final Type type = method.getParameterType(i);
				final SmtTerm parameter = source.get(layout.parameter(i));
				factBody.add(context.ints().range(type, parameter));

				if (context.arrayTypes().hasKind(type)) {
					factBody.add(Smt.or(Smt.eq(parameter, Smt.NULL), context.arrayTypes().kindOf(type)
							.test(Smt.read(source.get(layout.heap()), parameter))));
				}
			}

			context.system().addClause(ChcClause.rule(factBody.stream().filter((t) -> !t.equals(Smt.TRUE)).toList(),
					start, name(method) + ": entry (entry method, arbitrary inputs and heap)"));
		}

		// One rule group per Vimp unit, in body order.
		final var unitTranslator = new UnitToChcTranslator(context, layout, summary);

		for (final Unit unit : units) {
			unitTranslator.translate(unit);
		}
	}

	private static String name(final SootMethod method) {
		return method.getDeclaringClass().getShortName() + "." + method.getName();
	}

}
