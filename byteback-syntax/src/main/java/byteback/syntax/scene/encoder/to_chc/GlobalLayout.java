package byteback.syntax.scene.encoder.to_chc;

import java.util.List;

import byteback.syntax.chc.smt.SmtSort;

/**
 * The state components shared by all methods: they flow through calls, so they appear in the
 * entry/exit summaries. In this prototype the only global component is the heap (array objects
 * and their lengths); static fields and the contents maps of the map array model will be added
 * here later.
 */
public class GlobalLayout {

	// "%h": the current heap; "%h_in": its value when the current method was entered (kept so that
	// the exit summary can relate the heap before and after a call).
	private final StateComponent heap = new StateComponent(ChcNames.system("h"), SmtSort.HEAP,
			StateComponent.Kind.HEAP, null);

	private final StateComponent heapIn = new StateComponent(ChcNames.system("h_in"), SmtSort.HEAP,
			StateComponent.Kind.GLOBAL_IN, heap);

	public StateComponent heap() {
		return heap;
	}

	/** The global components, in order. */
	public List<StateComponent> components() {
		return List.of(heap);
	}

	/** One "value at entry" component per global component, in the same order. */
	public List<StateComponent> inComponents() {
		return List.of(heapIn);
	}

}
