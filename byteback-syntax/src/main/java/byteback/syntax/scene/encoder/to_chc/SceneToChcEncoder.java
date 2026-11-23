package byteback.syntax.scene.encoder.to_chc;

import java.util.stream.Collectors;

import byteback.syntax.chc.ChcDiagnostics;
import byteback.syntax.chc.ChcEncodingException;
import byteback.syntax.chc.ChcOptions;
import byteback.syntax.chc.ChcSystem;
import byteback.syntax.chc.SmtPrinter;
import byteback.syntax.printer.Printer;
import byteback.syntax.scene.encoder.SceneEncoder;
import soot.Scene;
import soot.SootMethod;

/**
 * Encodes the Vimp program of a scene as constrained Horn clauses (SMT-LIB, HORN logic, theory of
 * heaps, Eldarica v2.3 dialect): the counterpart of SceneToBplEncoder.
 *
 * Unlike the Boogie encoder, which prints class by class while visiting the scene, this encoder
 * first builds the whole system in memory (ChcSystem) and prints it at the end with SmtPrinter:
 * a clause's quantified variables, and the single declare-heap command listing all object kinds,
 * must be known before they are printed, and nothing must be printed if the program uses an
 * unsupported construct (a partial encoding could be unsound). In that case encodeScene throws
 * ChcEncodingException with all the diagnostics, before writing anything.
 *
 * Steps: select what is reachable from the entry methods; check that it is supported; check
 * that the split array model is sound; then translate behaviors (define-funs), declare the
 * summaries of all procedures, translate every procedure, and print.
 */
public class SceneToChcEncoder extends SceneEncoder {

	private final ChcOptions options;

	private final ChcDiagnostics diagnostics = new ChcDiagnostics();

	private ChcSystem system;

	public SceneToChcEncoder(final Printer printer, final ChcOptions options) {
		super(printer);
		this.options = options;
	}

	/** Errors and warnings of the last encoding. */
	public ChcDiagnostics getDiagnostics() {
		return diagnostics;
	}

	/** The system built by the last successful encoding (for statistics). */
	public ChcSystem getSystem() {
		return system;
	}

	/** Builds the system and prints it on the encoder's printer (same contract as SceneToBplEncoder). */
	@Override
	public void encodeScene(final Scene scene) {
		system = encode(scene);
		new SmtPrinter(printer).print(system);
	}

	/**
	 * Builds the Horn clause system of the scene without printing it. Throws
	 * ChcEncodingException (with all diagnostics) if the program cannot be encoded.
	 */
	public ChcSystem encode(final Scene scene) {
		// Analysis: what is encoded, can it be encoded, is the split array model sound for it.
		final Selection selection = new ChcMethodSelector(options, diagnostics).select(scene);
		new ChcSupportChecker(diagnostics).check(selection);
		new OwnershipAnalysis(diagnostics).analyse(selection);

		if (diagnostics.hasErrors()) {
			throw new ChcEncodingException(diagnostics);
		}

		// Translation: from here on every construct is supported (translators throw
		// ChcTranslationException otherwise, which would be a bug of the checker).
		final var result = new ChcSystem();
		final var global = new GlobalLayout();
		final ArrayTypes arrayTypes = ArrayTypes.collect(selection);
		final ArrayModel arrays = new SplitArrayModel(arrayTypes);
		final var context = new ChcContext(result, options, selection, global, arrayTypes, arrays);

		addHeader(result, context);
		result.setHeap(arrayTypes.declaration());

		for (final SootMethod behavior : selection.behaviors()) {
			new BehaviorToChcTranslator(context).translate(behavior);
		}

		// Summaries first: a call refers to the callee's entry/exit predicates.
		for (final SootMethod procedure : selection.procedures()) {
			context.addSummary(MethodSummary.declare(procedure, global, result));
		}

		for (final SootMethod procedure : selection.procedures()) {
			new MethodToChcTranslator(context).translate(procedure);
		}

		return result;
	}

	/** The header comments: what was encoded and under which assumptions (read before results). */
	private static void addHeader(final ChcSystem system, final ChcContext context) {
		final Selection selection = context.selection();
		system.addHeader("ByteBack CHC encoding (constrained Horn clauses, theory of heaps, Eldarica v2.3 dialect)");
		system.addHeader("sat = every assertion, contract and safety check holds; unsat = some goal is reachable");
		system.addHeader("entry methods: " + names(selection.entries()));
		system.addHeader("procedures: " + names(selection.procedures()));
		system.addHeader("behaviors: " + names(selection.behaviors()));
		system.addHeader("integer semantics: " + context.ints().description()
				+ "; specifications use mathematical integers");
		system.addHeader("array model: " + context.arrays().description());
		system.addHeader("assumptions: entry methods start from an arbitrary heap; free (assumed) conditions are"
				+ " ignored; implicit exceptions (null, bounds, division by zero) are errors");
	}

	private static String names(final java.util.List<SootMethod> methods) {
		return methods.isEmpty() ? "none"
				: methods.stream().map((method) -> method.getDeclaringClass().getShortName() + "." + method.getName())
						.collect(Collectors.joining(", "));
	}

}
