package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.Map;

import byteback.syntax.chc.ChcOptions;
import byteback.syntax.chc.ChcSystem;
import byteback.syntax.chc.ChcTranslationException;
import byteback.syntax.chc.DefineFun;
import soot.SootMethod;

/**
 * Everything the translators of one encoding share.
 *
 * Two integer semantics are kept: {@code ints} (the chosen mode) for procedural code, and
 * {@code specInts} (always unbounded) for specifications - behaviors and contracts - which
 * ByteBack interprets over mathematical integers (Boogie's int).
 */
public class ChcContext {

	private final ChcSystem system;

	private final ChcOptions options;

	private final Selection selection;

	private final GlobalLayout global;

	private final HeapTypes heapTypes;

	private final ArrayModel arrays;

	private final ObjectModel objects;

	private final IntSemantics ints;

	private final IntSemantics specInts;

	/** Upper bound on the number of inlined copies (beyond it, calls go through summaries). */
	public static final int MAX_COPIES = 500;

	/** The summary of each method translated on its own (entries, recursive methods, ...). */
	private final Map<SootMethod, MethodSummary> shared = new HashMap<>();

	/** Summaries declared but whose method is not translated yet (the encoder drains the queue). */
	private final Deque<MethodSummary> pending = new ArrayDeque<>();

	/** Number of inlined copies made of each method (the copy ids are "1", "2", ...). */
	private final Map<SootMethod, Integer> copyCount = new HashMap<>();

	private int copies = 0;

	private final Map<SootMethod, DefineFun> behaviors = new HashMap<>();

	public ChcContext(final ChcSystem system, final ChcOptions options, final Selection selection,
			final GlobalLayout global, final HeapTypes heapTypes, final ArrayModel arrays) {
		this.system = system;
		this.options = options;
		this.selection = selection;
		this.global = global;
		this.heapTypes = heapTypes;
		this.arrays = arrays;
		this.objects = new ObjectModel(heapTypes);
		this.ints = IntSemantics.of(options.intMode(), system);
		this.specInts = IntSemantics.of(ChcOptions.IntMode.UNBOUNDED, system);
	}

	public ChcSystem system() {
		return system;
	}

	public ChcOptions options() {
		return options;
	}

	public Selection selection() {
		return selection;
	}

	public GlobalLayout global() {
		return global;
	}

	/** The heap kinds (arrays and user classes) and the Java type facts. */
	public HeapTypes heapTypes() {
		return heapTypes;
	}

	/** The array model chosen for this encoding (split or map). */
	public ArrayModel arrays() {
		return arrays;
	}

	/** Objects of user classes: new, fields, receiver checks, casts. */
	public ObjectModel objects() {
		return objects;
	}

	public IntSemantics ints() {
		return ints;
	}

	public IntSemantics specInts() {
		return specInts;
	}

	/**
	 * The summary of a method translated on its own: declared (and queued for translation) on first
	 * use. Used for entry methods, for calls to recursive methods, and for every call when inlining
	 * is disabled (--no-chc-inline) or MAX_COPIES is reached.
	 */
	public MethodSummary shared(final SootMethod method) {
		if (!selection.procedures().contains(method)) {
			throw new ChcTranslationException("No summary for " + method.getSignature() + " (not selected)");
		}

		return shared.computeIfAbsent(method, (key) -> {
			final MethodSummary summary = MethodSummary.declare(key, global, system);
			pending.add(summary);

			return summary;
		});
	}

	/**
	 * True if a call to the callee is inlined (UnitToChcTranslator.translateInlinedCall): the
	 * callee is not recursive, inlining is enabled, and MAX_COPIES is not reached. Unfolding the
	 * calls of non-recursive methods terminates: the call graph restricted to them is acyclic.
	 */
	public boolean inlines(final SootMethod callee) {
		return options.inlineCalls() && !selection.recursive().contains(callee) && copies < MAX_COPIES;
	}

	/** A new copy id for a callee inlined at one more call site: "1", "2", ... */
	public String newCopy(final SootMethod callee) {
		copies++;

		return String.valueOf(copyCount.merge(callee, 1, Integer::sum));
	}

	/** The next copy to translate, or null when all declared copies have been translated. */
	public MethodSummary nextPending() {
		return pending.poll();
	}

	/** Number of inlined copies made so far (reported in the output header). */
	public int copies() {
		return copies;
	}

	/** Registers the define-fun of a behavior, so that later calls to it can be translated. */
	public void addBehavior(final SootMethod method, final DefineFun function) {
		behaviors.put(method, function);
	}

	/** The define-fun of a behavior; behaviors are translated callees first, so it must exist. */
	public DefineFun behavior(final SootMethod method) {
		final DefineFun function = behaviors.get(method);

		if (function == null) {
			throw new ChcTranslationException("Behavior " + method.getSignature() + " used before its definition");
		}

		return function;
	}

}
