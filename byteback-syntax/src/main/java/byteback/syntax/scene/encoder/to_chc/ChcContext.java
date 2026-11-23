package byteback.syntax.scene.encoder.to_chc;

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

	private final ArrayTypes arrayTypes;

	private final ArrayModel arrays;

	private final IntSemantics ints;

	private final IntSemantics specInts;

	private final Map<SootMethod, MethodSummary> summaries = new HashMap<>();

	private final Map<SootMethod, DefineFun> behaviors = new HashMap<>();

	public ChcContext(final ChcSystem system, final ChcOptions options, final Selection selection,
			final GlobalLayout global, final ArrayTypes arrayTypes, final ArrayModel arrays) {
		this.system = system;
		this.options = options;
		this.selection = selection;
		this.global = global;
		this.arrayTypes = arrayTypes;
		this.arrays = arrays;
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

	public ArrayTypes arrayTypes() {
		return arrayTypes;
	}

	public ArrayModel arrays() {
		return arrays;
	}

	public IntSemantics ints() {
		return ints;
	}

	public IntSemantics specInts() {
		return specInts;
	}

	/** Registers the entry/exit predicates of a procedure (declared before any body is translated). */
	public void addSummary(final MethodSummary summary) {
		summaries.put(summary.method(), summary);
	}

	/** The summary of a callee; fails if the callee was not selected (a selector bug). */
	public MethodSummary summary(final SootMethod method) {
		final MethodSummary summary = summaries.get(method);

		if (summary == null) {
			throw new ChcTranslationException("No summary for " + method.getSignature());
		}

		return summary;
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
