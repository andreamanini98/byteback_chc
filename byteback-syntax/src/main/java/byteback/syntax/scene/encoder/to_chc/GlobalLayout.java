package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.List;

import byteback.syntax.chc.smt.SmtSort;

/**
 * The state components shared by all methods: they flow through calls, so they appear in the
 * entry/exit summaries. They are the heap (array objects and their lengths, objects of user
 * classes with their fields) and, with the map array model, the contents maps %MI, %MB, %MR
 * (ArrayModel.globalComponents). Static fields would be added here too.
 *
 * Each global component G has a "value at entry" companion G_in (Kind.GLOBAL_IN), kept so that
 * the exit summary can relate the globals before and after a call.
 */
public class GlobalLayout {

	// "%h": the current heap; "%h_in": its value when the current method was entered.
	private final StateComponent heap = new StateComponent(ChcNames.system("h"), SmtSort.HEAP,
			StateComponent.Kind.HEAP, null);

	private final List<StateComponent> components = new ArrayList<>();

	private final List<StateComponent> inComponents = new ArrayList<>();

	/** The heap only (split array model). */
	public GlobalLayout() {
		this(List.of());
	}

	/** The heap followed by the given global components (e.g. the contents maps of the map model). */
	public GlobalLayout(final List<StateComponent> extra) {
		components.add(heap);
		components.addAll(extra);

		for (final StateComponent component : components) {
			// "%h" -> "%h_in", "%MI" -> "%MI_in"
			final String raw = component.name().replace("|", "").substring(1);
			inComponents.add(new StateComponent(ChcNames.system(raw + "_in"), component.sort(),
					StateComponent.Kind.GLOBAL_IN, component));
		}
	}

	public StateComponent heap() {
		return heap;
	}

	/** The global components, in order (the heap first). */
	public List<StateComponent> components() {
		return components;
	}

	/** One "value at entry" component per global component, in the same order. */
	public List<StateComponent> inComponents() {
		return inComponents;
	}

}
