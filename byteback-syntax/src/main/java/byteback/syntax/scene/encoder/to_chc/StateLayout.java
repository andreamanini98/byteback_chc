package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;

import byteback.syntax.chc.ChcPredicate;
import byteback.syntax.chc.ChcSystem;
import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;
import soot.Local;
import soot.SootMethod;
import soot.Unit;
import soot.VoidType;

/**
 * The complete state of one method and its per-unit predicates.
 *
 * Component order: globals, globals at entry, thrown flag, return value (if any), receiver "%this"
 * (instance methods), parameters (values at entry), locals sorted by name, array contents (split
 * model), and, for a copy inlined at a call site, the frame: the caller's non-global components
 * "%F_<name>" (see UnitToChcTranslator.translateInlinedCall). Every predicate of the
 * method has the same signature, so translating a statement is "replace some components" (all
 * locals in every predicate; restricting to live locals is a later optimisation).
 */
public class StateLayout {

	private final SootMethod method;

	/** Which copy of the method this layout belongs to ("" = shared, see MethodSummary). */
	private final String copy;

	private final GlobalLayout global;

	private final List<StateComponent> components = new ArrayList<>();

	private final List<StateComponent> parameters = new ArrayList<>();

	private final Map<Local, StateComponent> localComponents = new HashMap<>();

	private final Map<Local, StateComponent> contentsComponents = new HashMap<>();

	/** Inlined copies: the caller's component -> the frame component carrying it. */
	private final Map<StateComponent, StateComponent> frame = new HashMap<>();

	private final Map<Unit, Integer> unitIndex = new HashMap<>();

	private final List<ChcPredicate> unitPredicates = new ArrayList<>();

	private final StateComponent thrown;

	private final StateComponent returnValue;

	private final StateComponent receiver;

	/**
	 * Builds the component list of the method and declares one predicate per Vimp unit in the
	 * system (predicate k = "the program point just before unit k is executed").
	 */
	public StateLayout(final SootMethod method, final GlobalLayout global, final ArrayModel arrays,
			final ChcSystem system) {
		this(method, "", null, global, arrays, system);
	}

	/**
	 * The layout of a copy of the method inlined at a call site of the caller (copy id, e.g. "2"):
	 * the method's own components followed by the frame, one component per non-global component of
	 * the caller (whose own frame is thereby nested for inlining at several levels).
	 */
	public StateLayout(final SootMethod method, final String copy, final StateLayout caller,
			final GlobalLayout global, final ArrayModel arrays, final ChcSystem system) {
		this.method = method;
		this.copy = copy;
		this.global = global;
		components.addAll(global.components());
		components.addAll(global.inComponents());

		thrown = new StateComponent(ChcNames.system("thr"), SmtSort.BOOL, StateComponent.Kind.THROWN, null);
		components.add(thrown);

		if (method.getReturnType() != VoidType.v()) {
			returnValue = new StateComponent(ChcNames.system("ret"), ChcTypes.sortOf(method.getReturnType()),
					StateComponent.Kind.RETURN, null);
			components.add(returnValue);
		} else {
			returnValue = null;
		}

		// The receiver of an instance method: an input like the parameters (first argument of the
		// summaries, as in the Vimp call "m r0 a b"), never reassigned.
		if (!method.isStatic()) {
			receiver = new StateComponent(ChcNames.system("this"), SmtSort.ADDR, StateComponent.Kind.RECEIVER, null);
			components.add(receiver);
		} else {
			receiver = null;
		}

		for (int i = 0; i < method.getParameterCount(); i++) {
			final var parameter = new StateComponent(ChcNames.system("p" + i),
					ChcTypes.sortOf(method.getParameterType(i)), StateComponent.Kind.PARAMETER, i);
			parameters.add(parameter);
			components.add(parameter);
		}

		final var locals = new ArrayList<>(method.getActiveBody().getLocals());
		locals.sort(Comparator.comparing(Local::getName));
		final var usedNames = new HashSet<String>();
		final var contents = new ArrayList<StateComponent>();

		// Contents components are collected separately and appended after all locals, so that every
		// predicate reads "globals, flags, parameters, locals, contents" (easier to read).
		for (final Local local : locals) {
			if (!ChcTypes.isEncodable(local.getType())) {
				// Heap/Throwable/object locals: unused in supported programs (the checker rejects uses).
				continue;
			}

			// Two locals with the same name (possible in Jimple) get distinct symbols "x", "x!1", ...
			String rawName = local.getName();

			for (int k = 1; !usedNames.add(rawName); k++) {
				rawName = local.getName() + "!" + k;
			}

			final String name = ChcNames.local(rawName);

			final var component = new StateComponent(name, ChcTypes.sortOf(local.getType()),
					StateComponent.Kind.LOCAL, local);
			components.add(component);
			localComponents.put(local, component);

			final StateComponent contentsComponent = arrays.contentsComponent(local, rawName);

			if (contentsComponent != null) {
				contents.add(contentsComponent);
				contentsComponents.put(local, contentsComponent);
			}
		}

		components.addAll(contents);

		if (caller != null) {
			for (final StateComponent component : caller.components()) {
				if (global.components().contains(component)) {
					continue; // the globals are shared: the callee updates them
				}

				final String raw = component.name().replace("|", "").replace("%", "");
				final var frameComponent = new StateComponent(ChcNames.system("F_" + raw), component.sort(),
						StateComponent.Kind.FRAME, component);
				components.add(frameComponent);
				frame.put(component, frameComponent);
			}
		}

		final List<SmtSort> sorts = components.stream().map(StateComponent::sort).toList();
		int k = 0;

		for (final Unit unit : method.getActiveBody().getUnits()) {
			unitIndex.put(unit, k);
			unitPredicates.add(system.addPredicate(new ChcPredicate(ChcNames.unitPredicate(method, copy, k), sorts)));
			k++;
		}
	}

	public SootMethod method() {
		return method;
	}

	/** The copy id of the method ("" for the shared copy). */
	public String copy() {
		return copy;
	}

	public GlobalLayout global() {
		return global;
	}

	/**
	 * A state where every component is its own clause variable. This is the source state of
	 * every clause; the target state is derived from it with State.with().
	 */
	public State freshState() {
		final var values = new HashMap<StateComponent, SmtTerm>();

		for (final StateComponent component : components) {
			values.put(component, component.var());
		}

		return new State(List.copyOf(components), values);
	}

	/**
	 * A state with explicit values for every component (e.g. the callee's first state built from
	 * the caller's terms in an inlined call). Every component must have a value.
	 */
	public State state(final Map<StateComponent, SmtTerm> values) {
		for (final StateComponent component : components) {
			if (!values.containsKey(component)) {
				throw new ChcTranslationException("No value for component " + component.name());
			}
		}

		return new State(List.copyOf(components), new HashMap<>(values));
	}

	/** The frame component carrying a caller's component (inlined copies only). */
	public StateComponent frameOf(final StateComponent callerComponent) {
		final StateComponent component = frame.get(callerComponent);

		if (component == null) {
			throw new ChcTranslationException("No frame component for " + callerComponent.name());
		}

		return component;
	}

	/** The predicate of the program point before the given unit. */
	public ChcPredicate predicateOf(final Unit unit) {
		return unitPredicates.get(indexOf(unit));
	}

	/** Position of the unit in the body (0-based), as used in predicate names and comments. */
	public int indexOf(final Unit unit) {
		final Integer index = unitIndex.get(unit);

		if (index == null) {
			throw new ChcTranslationException("Unit not in method " + method.getSignature() + ": " + unit);
		}

		return index;
	}

	/** The component holding a local; fails for locals of unsupported types (a checker bug). */
	public StateComponent local(final Local local) {
		final StateComponent component = localComponents.get(local);

		if (component == null) {
			throw new ChcTranslationException("Local " + local + " of type " + local.getType()
					+ " has no state component in " + method.getSignature());
		}

		return component;
	}

	/** The contents component of an array local (split model), or null. */
	public StateComponent contents(final Local local) {
		return contentsComponents.get(local);
	}

	/** The component "%p<index>": the value of a parameter at entry (never assigned). */
	public StateComponent parameter(final int index) {
		return parameters.get(index);
	}

	public List<StateComponent> parameters() {
		return parameters;
	}

	/** The receiver "%this" of an instance method; fails for static methods. */
	public StateComponent receiver() {
		if (receiver == null) {
			throw new ChcTranslationException("Static method " + method.getSignature() + " has no receiver");
		}

		return receiver;
	}

	public boolean hasReceiver() {
		return receiver != null;
	}

	/**
	 * The inputs of the method in summary order: the receiver (instance methods), then the
	 * parameters. These are the first arguments of entry_m and exit_m.
	 */
	public List<StateComponent> inputs() {
		final var inputs = new ArrayList<StateComponent>();

		if (receiver != null) {
			inputs.add(receiver);
		}

		inputs.addAll(parameters);

		return inputs;
	}

	public StateComponent thrown() {
		return thrown;
	}

	public StateComponent returnValue() {
		if (returnValue == null) {
			throw new ChcTranslationException("Method " + method.getSignature() + " has no return value");
		}

		return returnValue;
	}

	public boolean hasReturnValue() {
		return returnValue != null;
	}

	public StateComponent heap() {
		return global.heap();
	}

	/** All components, in predicate argument order. */
	public List<StateComponent> components() {
		return components;
	}

}
