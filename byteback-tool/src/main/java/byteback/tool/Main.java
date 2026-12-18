package byteback.tool;

import java.io.File;
import java.io.FileWriter;
import java.io.IOException;
import java.io.PrintWriter;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Optional;
import java.util.concurrent.Callable;

import byteback.syntax.chc.ChcEncodingException;
import byteback.syntax.chc.ChcOptions;
import byteback.syntax.chc.ChcSystem;
import byteback.syntax.chc.SmtPrinter;
import byteback.syntax.printer.Printer;
import byteback.syntax.scene.encoder.to_bpl.SceneToBplEncoder;
import byteback.syntax.scene.encoder.to_chc.SceneToChcEncoder;
import byteback.syntax.scene.transformer.ConditionsTagPropagator;
import byteback.syntax.scene.transformer.ImplementationPropagator;
import byteback.syntax.scene.transformer.MethodResolver;
import byteback.syntax.scene.type.declaration.member.method.body.transformer.*;
import byteback.syntax.scene.type.declaration.member.method.body.unit.transformer.CallStmtTransformer;
import byteback.syntax.scene.type.declaration.member.method.body.unit.transformer.InvokeAssigner;
import byteback.syntax.scene.type.declaration.member.method.body.unit.transformer.LogicConstantTransformer;
import byteback.syntax.scene.type.declaration.member.method.body.unit.transformer.SpecificationStmtTransformer;
import byteback.syntax.scene.type.declaration.member.method.body.unit.transformer.ThrownAssignmentTransformer;
import byteback.syntax.scene.type.declaration.member.method.body.value.transformer.CallExprTransformer;
import byteback.syntax.scene.type.declaration.member.method.body.value.transformer.ConditionalExprTransformer;
import byteback.syntax.scene.type.declaration.member.method.body.value.transformer.GhostInliner;
import byteback.syntax.scene.type.declaration.member.method.body.value.transformer.OldExprTransformer;
import byteback.syntax.scene.type.declaration.member.method.body.value.transformer.ThrownExprTransformer;
import byteback.syntax.scene.type.declaration.member.method.tag.BehaviorTagMarker;
import byteback.syntax.scene.type.declaration.member.method.tag.TwoStateTagMarker;
import byteback.syntax.scene.type.declaration.member.method.transformer.ConditionsTagger;
import byteback.syntax.scene.type.declaration.member.method.transformer.HeapReadTransformer;
import byteback.syntax.scene.type.declaration.member.method.transformer.InvariantInstantiator;
import byteback.syntax.scene.type.declaration.member.method.transformer.ModifierTagger;
import byteback.syntax.scene.type.declaration.member.method.transformer.OldHeapReadTransformer;
import byteback.syntax.scene.type.declaration.transformer.ClassInvariantTagger;
import byteback.syntax.scene.type.declaration.transformer.HierarchyAxiomTagger;
import picocli.CommandLine;
import picocli.CommandLine.Command;
import picocli.CommandLine.Option;
import soot.*;
import soot.javaToJimple.DefaultLocalGenerator;
import soot.jimple.toolkits.scalar.LocalNameStandardizer;
import soot.options.Options;
import soot.toolkits.scalar.UnusedLocalEliminator;

@Command(name = "byteback", mixinStandardHelpOptions = true, description = "")
public class Main implements Callable<Integer> {

	@Option(names = "--help", help = true)
	private boolean help;

	@Option(names = { "-cp", "--classpath" }, description = "Conversion classpath", required = true)
	private List<Path> classPaths;

	@Option(names = { "-c", "--class" }, description = "Starting class for the conversion", required = true)
	private List<String> startingClasses;

	@Option(names = { "-p", "--prelude" }, description = "Path to the prelude file")
	private Path preludePath;

	@Option(names = { "--npe" }, description = "Models implicit NullPointerExceptions")
	public boolean transformNullCheck = false;

	@Option(names = { "--iobe" }, description = "Models implicit IndexOutOfBoundsExceptions")
	public boolean transformArrayCheck = false;

	@Option(names = { "--cce" }, description = "Models implicit ClassCastExceptions")
	public boolean transformClassCastCheck = false;

	@Option(names = { "--nas" }, description = "Models implicit NegativeArraySizeExceptions")
	public boolean transformNegativeArraySizeCheck = false;

	@Option(names = { "--dbz" }, description = "Models implicit DivisionByZeroExceptions")
	public boolean transformDivisionByZeroCheck = false;

	@Option(names = { "--strict" }, description = "Enforce the absence of implicit exceptions")
	public boolean transformStrictCheck = false;

	@Option(names = { "-o", "--output" }, description = "Path to the output Boogie verification conditions")
	private Path outputPath;

	// Backend selection. Both flags are negatable (--no-bpl / --no-chc) so each encoding can be
	// switched on or off independently; the defaults keep the historical behavior (Boogie only).
	@Option(names = { "--bpl" }, negatable = true, defaultValue = "true", fallbackValue = "true",
			description = "Emit the Boogie encoding (default: ${DEFAULT-VALUE}; disable with --no-bpl)")
	private boolean bplEnabled;

	@Option(names = { "--chc" }, negatable = true, defaultValue = "false", fallbackValue = "true",
			description = "Emit the constrained Horn clause (SMT-LIB) encoding (default: ${DEFAULT-VALUE})")
	private boolean chcEnabled;

	@Option(names = { "--chc-output" },
			description = "Path to the output CHC file (default: the -o path with extension .smt2)")
	private Path chcOutputPath;

	@Option(names = { "--chc-entry" }, split = ",",
			description = "Entry method name(s) for the CHC encoding, searched in the -c classes (default: main)")
	private List<String> chcEntryMethods = new ArrayList<>();

	@Option(names = { "--chc-int-semantics" }, defaultValue = "checked",
			description = "Integer semantics of the CHC encoding: unbounded, checked or wrap (default: ${DEFAULT-VALUE})")
	private String chcIntSemantics;

	// Array model of the CHC encoding (milestone C): split is fast but only sound without
	// aliasing, map is alias-safe; auto picks split when OwnershipAnalysis proves it sound.
	@Option(names = { "--chc-array-model" }, defaultValue = "auto",
			description = "Array model of the CHC encoding: auto, split or map (default: ${DEFAULT-VALUE})")
	private String chcArrayModel;

	// Per-call-site copies of non-recursive callees (on by default): Eldarica cannot share one
	// summary of a heap-changing method (e.g. a constructor) between several call sites.
	@Option(names = { "--chc-inline" }, negatable = true, defaultValue = "true", fallbackValue = "true",
			description = "Copy the clauses of non-recursive callees for each call site (default: ${DEFAULT-VALUE};"
					+ " disable with --no-chc-inline)")
	private boolean chcInline;

	public boolean getHelp() {
		return help;
	}

	public List<Path> getClassPaths() {
		return classPaths;
	}

	public String formatClassPaths() {
		StringBuilder finalClassPath = new StringBuilder();

		for (final Path cp : getClassPaths()) {
			finalClassPath.append(File.pathSeparator).append(cp);
		}

		return finalClassPath.toString();
	}

	public List<String> getStartingClasses() {
		return startingClasses;
	}

	public Path getPreludePath() {
		return preludePath;
	}

	public Path getOutputPath() {
		return outputPath;
	}

	public boolean isBplEnabled() {
		return bplEnabled;
	}

	public boolean isChcEnabled() {
		return chcEnabled;
	}

	public Path getChcOutputPath() {
		if (chcOutputPath != null) {
			return chcOutputPath;
		}

		return withExtension(outputPath, ".smt2");
	}

	private static Path withExtension(final Path path, final String extension) {
		return Path.of(path.toString().replaceFirst("\\.[^.]+$", "") + extension);
	}

	// Checks the backend options before any (expensive) Soot work is done. Returns an error message,
	// or null when the combination is valid.
	private String validateBackendOptions() {
		if (!bplEnabled && !chcEnabled) {
			return "no backend selected: enable at least one of --bpl or --chc";
		}

		if (bplEnabled && outputPath == null) {
			return "the Boogie backend requires an output path (-o)";
		}

		if (chcEnabled && outputPath == null && chcOutputPath == null) {
			return "the CHC backend requires an output path (--chc-output or -o)";
		}

		if (bplEnabled && chcEnabled && getChcOutputPath().toAbsolutePath().normalize()
				.equals(outputPath.toAbsolutePath().normalize())) {
			return "the Boogie and CHC outputs would be written to the same file: " + outputPath;
		}

		if (chcEnabled) {
			try {
				ChcOptions.parseIntMode(chcIntSemantics);
				ChcOptions.parseArrayModel(chcArrayModel);
			} catch (final IllegalArgumentException exception) {
				return exception.getMessage();
			}
		}

		return null;
	}

	// Base path for auxiliary outputs (the .vimp dump): the Boogie output if present, otherwise the
	// CHC output.
	private Path getBaseOutputPath() {
		return outputPath != null ? outputPath : getChcOutputPath();
	}

	// Entry point of the CHC backend: the counterpart of Printer + SceneToBplEncoder. The encoder
	// builds the whole Horn clause system before printing, and throws ChcEncodingException (with
	// every unsupported construct listed) before writing anything; the file that the Printer
	// already created is then deleted, so a stale or empty .smt2 is never mistaken for a result.
	// Returns the exit code: 0 on success, 3 if the program cannot be encoded.
	private int encodeChc(final Scene scene, final Path path) throws IOException {
		final var chcOptions = new ChcOptions(startingClasses, chcEntryMethods,
				ChcOptions.parseIntMode(chcIntSemantics), ChcOptions.parseArrayModel(chcArrayModel), chcInline);
		final var encoder = new SceneToChcEncoder(null, chcOptions);
		final ChcSystem system;

		try {
			system = encoder.encode(scene);
		} catch (final ChcEncodingException exception) {
			exception.getDiagnostics().printTo(System.err);
			Files.deleteIfExists(path);
			return 3;
		}

		try (final Printer printer = new Printer(path.toString())) {
			new SmtPrinter(printer).print(system);
		}

		encoder.getDiagnostics().printTo(System.err);
		System.out.println("CHC encoding written to " + path + " (" + system.getPredicates().size() + " predicates, "
				+ system.getClauses().size() + " clauses, " + system.getGoalCount() + " goals)");

		return 0;
	}

	private CheckTransformer strictifyCheckTransformer(final CheckTransformer checkTransformer) {
		if (transformStrictCheck) {
			return new StrictCheckTransformer(checkTransformer);
		} else {
			return checkTransformer;
		}
	}

	// BBLib "ghost" specification classes (see @Ghost.Attach): each is a stub class whose methods
	// throw UnsupportedOperationException and exist only to carry Contract annotations. Once loaded,
	// ImplementationPropagator moves their annotated methods onto the real classes they @Attach to
	// (e.g. NullPointerExceptionSpec -> java.lang.NullPointerException), so JDK/runtime classes that
	// ByteBack cannot modify directly can still be given a formal specification. They are always
	// loaded regardless of which user classes are being verified, since any program can reach them.
	private final String[] ghostClasses = new String[] {
			"byteback.specification.ghost.ArithmeticExceptionSpec",
			"byteback.specification.ghost.ClassCastExceptionSpec",
			"byteback.specification.ghost.ExceptionSpec",
			"byteback.specification.ghost.IllegalArgumentExceptionSpec",
			"byteback.specification.ghost.IndexOutOfBoundsExceptionSpec",
			"byteback.specification.ghost.InvokeDynamicSpec",
			"byteback.specification.ghost.KotlinIntrinsicsSpec",
			"byteback.specification.ghost.NegativeArraySizeExceptionSpec",
			"byteback.specification.ghost.NoSuchElementExceptionSpec",
			"byteback.specification.ghost.NullPointerExceptionSpec",
			"byteback.specification.ghost.ObjectSpec",
			"byteback.specification.ghost.RuntimeExceptionSpec",
			"byteback.specification.ghost.UnsupportedOperationExceptionSpec"
	};

	public Integer call() throws Exception {
		final String backendError = validateBackendOptions();

		if (backendError != null) {
			System.err.println("error: " + backendError);
			return 2;
		}

		final long startTime = System.currentTimeMillis();
		final Options options = Options.v();
		final Scene scene = Scene.v();

		// We will add the classes using Options.v().classes, instead of using the Soot
		// main.
		final List<String> startingClasses = getStartingClasses();
		startingClasses.addAll(List.of(ghostClasses));

		options.set_allow_phantom_refs(true);
		options.set_weak_map_structures(true);
		options.classes().addAll(startingClasses);

		// By default, Soot includes the $CLASSPATH env variable. To this we append the
		// classpath specified by the user.
		options.set_prepend_classpath(true);
		options.set_soot_classpath(formatClassPaths());
		options.set_output_format(Options.output_format_none);

		// Keeping the original names makes debugging the output simpler (though it is
		// not strictly necessary).
		options.setPhaseOption("jb", "use-original-names:true");

		// Transformations
		// checkTransformers collects the CheckTransformer for each implicit-exception kind whose flag
		// is set; each one is run later, per method body, to insert an explicit guard-and-throw before
		// any statement that could trigger that exception (or, under --strict, an "assert false" proof
		// obligation instead of a throw - see StrictCheckTransformer/strictifyCheckTransformer above).
		//
		// Each exception type is registered as a basic Scene class at SIGNATURES level unconditionally,
		// since ByteBack may need to reference the type (e.g. to construct/throw it) even when the
		// corresponding check is not requested.
		final var checkTransformers = new ArrayList<CheckTransformer>();

		scene.addBasicClass("java.lang.NullPointerException", SootClass.SIGNATURES);

		if (transformNullCheck) {
			checkTransformers.add(strictifyCheckTransformer(new NullCheckTransformer(scene)));
		}

		scene.addBasicClass("java.lang.IndexOutOfBoundsException", SootClass.SIGNATURES);

		if (transformArrayCheck) {
			checkTransformers.add(strictifyCheckTransformer(new IndexCheckTransformer(scene)));
		}

		scene.addBasicClass("java.lang.ArithmeticException", SootClass.SIGNATURES);

		if (transformDivisionByZeroCheck) {
			checkTransformers.add(strictifyCheckTransformer(new DivisionByZeroCheckTransformer(scene)));
		}

		scene.addBasicClass("java.lang.NegativeArraySizeException", SootClass.SIGNATURES);

		if (transformNegativeArraySizeCheck) {
			checkTransformers.add(strictifyCheckTransformer(new ArraySizeCheckTransformer(scene)));
		}

		scene.addBasicClass("java.lang.ClassCastException", SootClass.SIGNATURES);

		if (transformClassCastCheck) {
			checkTransformers.add(strictifyCheckTransformer(new CastCheckTransformer(scene)));
		}

		// loadNecessaryClasses() has Soot actually resolve every class registered above (entry classes,
		// ghost classes, exception classes) by reading .class files off the classpath, to whatever
		// resolving level each one needs (HIERARCHY < SIGNATURES < BODIES). runPacks() then runs Soot's
		// own built-in pipeline over what got resolved to BODIES, producing plain Jimple IR - ordinary
		// JVM semantics (real switch/return/invoke*, implicit exceptions), with none of ByteBack's own
		// transformations applied yet.
		scene.loadNecessaryClasses();
		PackManager.v().runPacks();

		// DEBUG: dump the raw Jimple body of every resolved, concrete method immediately after Soot's
		// pipeline, before any ByteBack transformer runs. Classes below SIGNATURES (e.g. a phantom class
		// pulled in transitively) have no method table yet, so getMethods() would throw - skip those.
		for (final SootClass sootClass : scene.getClasses()) {
			if (sootClass.resolvingLevel() < SootClass.SIGNATURES) {
				continue;
			}

			for (final SootMethod sootMethod : sootClass.getMethods()) {
				if (sootMethod.hasActiveBody()) {
					System.out.println(sootMethod.getActiveBody());
				}
			}
		}

		// MethodResolver scans every call site (InvokeExpr) in every resolved body for its target
		// SootMethodRef. If phantom-class tolerance (set_allow_phantom_refs above) left the target
		// unresolved - i.e. its declaring class exists but was never resolved deeply enough to have a
		// populated method table - it fabricates a stub SootMethod (abstract, no body, matching
		// signature) on the declaring class, so later code that resolves the reference always gets a
		// real object instead of null/a crash.
		MethodResolver.v().transformScene(scene);

		// ModifierTagger reads BBLib's Contract annotations off every method and converts each into
		// ByteBack's internal Tag representation: most become a cheap boolean marker (e.g. @Behavior ->
		// BehaviorTagMarker) that later passes check with hasTag(); @Abstract instead flips the real
		// Modifier.ABSTRACT bit; @Prelude stores its literal string in a PreludeTag. No semantic
		// (Vimp) content is built here, just annotation -> tag/modifier translation.
		ModifierTagger.v().transformScene(scene);

		// ConditionsTagger does the same annotation-reading, but for the contract-condition annotations
		// (@Require, @Ensure, @Return, @Raise): each is resolved into an actual Vimp boolean expression
		// (e.g. @Return(when=...) becomes old(behavior) ==> thrown == unit) and accumulated into a
		// PreconditionsTag/PostconditionsTag on the method.
		ConditionsTagger.v().transformScene(scene);

		// ClassInvariantTagger is the class-level analogue: reads @InvariantOnly/@ClassInvariant off
		// each class, resolves the named behavior into a Vimp expression, and accumulates it into an
		// InvariantsTag on the SootClass, to be instantiated per-object later (InvariantInstantiator).
		ClassInvariantTagger.v().transformScene(scene);

		// ImplementationPropagator implements @Ghost.Attach: for every ghost/plugin class carrying
		// @Attach("some.real.Class"), it copies the plugin class's tags onto the real (attached) class,
		// then clones each plugin method - complete with the tags MethodResolver/ModifierTagger/
		// ConditionsTagger already built for it - and replaces any real method of the same signature on
		// the attached class with that clone. This is what lets a JDK class ByteBack never compiled
		// (e.g. java.lang.NullPointerException) end up with a formally specified, tag-carrying
		// implementation in the Scene. Runs last in this block so the tags it propagates are complete.
		ImplementationPropagator.v().transformScene(scene);

		// From here on, every non-abstract, concrete method body is progressively rewritten in place,
		// one BodyTransformer at a time, from plain Jimple into Vimp: each Body is a PatchingChain<Unit>
		// (an ordered, structurally-safe list of Jimple statements - Units - such as IdentityStmt,
		// AssignStmt, IfStmt, ReturnStmt), each Unit holding its operands as mutable ValueBoxes wrapping
		// Values (locals, constants, expressions). Skips classes below SIGNATURES (no method table) and
		// methods with no active body (abstract methods, or the fabricated stubs MethodResolver/
		// ImplementationPropagator may have introduced).
		//
		// Vimp dump: derive a `.vimp` sibling of the -o Boogie output (swap its extension) and
		// truncate it once, here, before the loop - so re-running the tool doesn't append onto a
		// previous execution's output. Each concrete method's fully-transformed Vimp body is then
		// appended to it as the loop below progresses (see vimpWriter.println(body) further down,
		// replacing the earlier System.out.println debug dump), and the writer is closed once after
		// the loop so the file ends up holding exactly the bodies from this one execution.
		final Path vimpOutputPath = withExtension(getBaseOutputPath(), ".vimp");
		final PrintWriter vimpWriter = new PrintWriter(new FileWriter(vimpOutputPath.toFile(), false));

		for (final SootClass sootClass : scene.getClasses()) {
			if (sootClass.resolvingLevel() <= SootClass.SIGNATURES) {
				continue;
			}

			for (final SootMethod sootMethod : sootClass.getMethods()) {
				if (sootMethod.isAbstract() || !sootMethod.hasActiveBody()) {
					continue;
				}

				final Body body = sootMethod.getActiveBody();

				// LogicConstantTransformer recovers the boolean/int distinction that bytecode's Jimple
				// representation loses (the JVM has no boolean type - booleans are ints 0/1, so a literal
				// 0/1 used as a boolean is syntactically identical to the integer 0/1). It inspects each
				// unit's context to find value-slots where a boolean is expected (an assignment whose LHS
				// is boolean-typed, an if/assert/assume condition, a boolean-typed call argument, or the
				// return value of a boolean-returning method - recursing into & / | operands), and
				// replaces any IntConstant found there with a genuine LogicConstant (true for >= 1, false
				// for < 1). This is ByteBack's implementation of the paper's V_type/V_exp boolean-constant
				// rule (Paganoni & Furia, iFM 2023, Sec. 3.2 "Boolean Expressions").
				new LogicConstantTransformer(sootMethod.getReturnType()).transformBody(body);

				// InvokeFilter deletes call statements to @Ignore-d methods outright. This is the
				// consumer half of a mark/check pair with ModifierTagger (run earlier, scene-wide, in the
				// tagging block above): when ModifierTagger sees @Ignore on a method's annotations, it
				// calls IgnoreTagMarker.v().flag(sootMethod), which attaches the shared IgnoreTag.v()
				// singleton (Soot's Host.addTag - a plain "is this present" marker, no payload) to that
				// SootMethod. Here, for every InvokeStmt in the body, InvokeFilter resolves the actual
				// SootMethod being called and asks IgnoreTagMarker.v().hasTag(invokedMethod); if
				// ModifierTagger flagged it earlier, the whole call statement is removed from the body's
				// PatchingChain, so its side effect never reaches Vimp/Boogie encoding. (Resolving a real
				// SootMethod from the call is safe here precisely because MethodResolver guaranteed one
				// exists, even for calls into phantom classes - see the tagging block above.)
				InvokeFilter.v().transformBody(body);

				// GhostInliner erases the Ghost.of(type, object) compile-time type-cast trick. Ghost.of is
				// a generic stub (<T> T of(Class<T> type, Object object)) that BBLib spec code uses to call
				// ghost/model methods on a real object, e.g. Ghost.of(CollectionSpec.class, r).size(): since
				// Ghost.of's inferred return type is CollectionSpec, javac lets .size() typecheck as a call
				// on CollectionSpec, even though r is really a List. For every use-value in the body
				// (recursing into nested expressions), GhostInliner recognises this exact shape - a static
				// call whose declaring class is BBLibNames.isGhostClass (i.e. literally the one class
				// byteback.specification.ghost.Ghost, not "any ghost/spec class") named "of" - and replaces
				// the whole call, in place, with just its second argument (the real object), discarding the
				// Class<T> type-tag. The surrounding invoke expression still statically targets
				// CollectionSpec.size(), now with the real object as receiver - which resolves consistently
				// because ImplementationPropagator (in the tagging block above) already cloned
				// CollectionSpec's @Attach("java.util.Collection") methods onto Collection's hierarchy.
				GhostInliner.v().transformBody(body);

				// This block only runs for ordinary implementation methods (contract/ghost methods have
				// no real bytecode control flow to normalize - see BehaviorExprFolder below instead). Each
				// pass strips a Java-bytecode-specific control construct down to Vimp's small if/goto core:
				// - SwitchEliminator desugars tableswitch/lookupswitch into a chain of `base == value`
				//   IfStmts (one per case), ending in a GotoStmt to the default target.
				// - ReturnEliminator rewrites every ReturnStmt/ReturnVoidStmt into an assignment to the
				//   @return ReturnRef (redirecting any jumps to the old return unit) followed by a Vimp
				//   `yield` statement, so later passes see a single, uniform exit shape.
				// - IfConditionExtractor hoists each IfStmt's condition expression out into a fresh
				//   boolean local (`tmp = condition; if (tmp) goto target`), so downstream value
				//   transformers (old(), thrown(), quantifiers, ...) always find conditions in an
				//   assignment RHS rather than embedded directly inside a branch.
				if (!BehaviorTagMarker.v().hasTag(sootMethod)) {
					SwitchEliminator.v().transformBody(body);
					ReturnEliminator.v().transformBody(body);
					IfConditionExtractor.v().transformBody(body);
				}

				// ExplicitTypeCaster makes every implicit RHS-to-LHS coercion in an AssignStmt explicit:
				// for each assignment, if the right-hand value's type differs from the left-hand type, it
				// wraps the RHS in an explicit CastExpr (recursing into arithmetic/logical/comparison
				// BinopExpr operands first, casting both sides to their joined type before the outer
				// check). This runs after switch/return/if desugaring so it sees the normalized Vimp
				// control flow, and before CallExprTransformer/the encoder so no later pass - least of all
				// the Boogie encoder - ever has to infer a coercion; it can just print the cast that's
				// already there.
				ExplicitTypeCaster.v().transformBody(body);

				// CallExprTransformer turns calls to @Behavior-tagged methods (marked earlier by
				// ModifierTagger) from ordinary dispatched invocations into receiver-less, purely
				// applicative CallExprs - the model treats a behavioral method as a mathematical/
				// uninterpreted function rather than something with virtual dispatch. As a ValueTransformer
				// it runs over every use-ValueBox in each unit (recursively, including InvokeExprs nested
				// inside a larger expression, not just a unit's top-level value): if the boxed value is an
				// InvokeExpr whose resolved target has the @Behavior tag, it builds the new argument list -
				// the original args, with the receiver prepended as arg 0 if the call was an
				// InstanceInvokeExpr (so `x.m(y)` becomes `m(x, y)`) - and swaps the box's value for
				// Vimp.v().newCallExpr(methodRef, args).
				CallExprTransformer.v().transformBody(body);
				// QuantifierValueTransformer desugars BBLib's quantifier idiom into a genuine Vimp
				// ForallExpr/ExistsExpr. In BBLib, `Bindings.integer()/.real()/.bool()/.reference(Class)` are
				// dummy calls (returning 0/0.0/false/null) whose only purpose is to declare a bound local at
				// compile time, and `Quantifiers.forall($, p)`/`exists($, p)` are overloaded per primitive
				// type just to pin that local's type. For each AssignStmt whose RHS calls Bindings, the
				// assignment is deleted outright (it has no real runtime value); for each StaticInvokeExpr
				// targeting Quantifiers, it re-finds and removes every unit that defines the bound local (via
				// SimpleLocalDefs reaching-definitions, as a belt-and-suspenders on top of the first deletion),
				// then swaps the call for Vimp.v().newForallExpr/newExistsExpr(bindings, condition) based on
				// the invoked method's name. Runs after CallExprTransformer so `Quantifiers`/`Bindings` calls
				// (never @Behavior methods themselves) are still ordinary InvokeExprs at this point.
				QuantifierValueTransformer.v().transformBody(body);
				// OldExprTransformer recognizes calls to byteback.specification.Special.old(value) - an
				// identity function overloaded per primitive type plus a generic <T> T old(T), used purely as
				// a marker in @Ensure-style postconditions to refer to a value as it was in the method's
				// pre-state. For each use-value in the body (recursing into subexpressions), if it's an
				// InvokeExpr targeting Special.old, it wraps the call's single argument in an OldExpr (a unary
				// node - same shape as the wrapped operand, just tagged as pre-state) and swaps it in. This is
				// what lets OldHeapReadTransformer (run later, scene-wide) redirect heap reads nested inside
				// old(...) to the pre-state heap snapshot that OldHeapLocalInserter introduces for methods
				// ModifierTagger already flagged with TwoStateTagMarker.
				OldExprTransformer.v().transformBody(body);
				// ThrownExprTransformer recognizes calls to byteback.specification.Contract.thrown() - a
				// no-op marker method used in postconditions (e.g. @Ensure/@Raise) to refer to whatever
				// exception the method threw. For each use-value in the body, if it's an InvokeExpr targeting
				// Contract.thrown, it swaps in a ThrownRef: unlike OldExpr/CallExpr, this is an IdentityRef/
				// ConcreteRef pseudo-variable (the same kind as @this/@parameter0/@caughtexception) that can
				// also be assigned to. ByteBack models exceptional control flow by assigning to this same
				// @thrown slot along guarded branches (see GuardTransformer, further down) instead of real JVM
				// exception propagation; ThrownLocalInserter/ThrownAssignmentTransformer/ThrownAssumptionInserter
				// later back it with a genuine local per method, so this transformer only needs to make the
				// read side (`thrown()` in contracts) target that one consistent pseudo-variable.
				ThrownExprTransformer.v().transformBody(body);
				// ConditionalExprTransformer recognizes calls to byteback.specification.Special.conditional
				// (overloaded per primitive type plus a generic <T>, each body just an ordinary if/else - same
				// idiom family as Special.old/Contract.thrown/Bindings+Quantifiers) and swaps them for a
				// genuine ternary ConditionalExpr ("if cond then thenValue else elseValue"). Its type is the
				// join of the then/else branches' types - the same join logic ExplicitTypeCaster uses for
				// binop operands - which is why ExplicitTypeCaster runs earlier in this block. This is the
				// last of the five idiom-folding transformers (Call/Quantifier/Old/Thrown/Conditional), so
				// every BBLib marker-call idiom is now a first-class Vimp value node before any later,
				// contract- or heap-specific pass runs.
				ConditionalExprTransformer.v().transformBody(body);

				if (!BehaviorTagMarker.v().hasTag(sootMethod)) {
					// DefaultLocalGenerator (soot.javaToJimple) mints fresh, uniquely-named locals for this
					// body - reusing an existing local of the right type where one is available, instead of
					// always creating a new one. It's handed to InvokeAssigner below, which needs a fresh
					// local per value-discarding invoke statement it rewrites into an assignment, so that
					// later passes have a named variable to refer to instead of a dropped call result.
					final var localGenerator = new DefaultLocalGenerator(body);

					ThisAssumptionInserter.v().transformBody(body);
					ThrownAssumptionInserter.v().transformBody(body);

					// Real bytecode compiles a catch handler's entry to an IdentityStmt binding a local to
					// CaughtExceptionRef (`t = @caughtexception`) - the JVM's own implicit mechanism for
					// handing the handler the thrown object. ByteBack doesn't model exceptions through real
					// JVM propagation though; it tracks them through the @thrown ghost slot that
					// ThrownAssumptionInserter just initialized to `unit` and that GuardTransformer (further
					// down) assigns real values into along guarded exceptional branches. So this rewires
					// every such identity statement into an ordinary assignment from @thrown instead
					// (`t = @thrown`), keeping @thrown the single source of truth for "what was thrown"
					// instead of also relying on the JVM's own exception-ref mechanism.
					ThrownAssignmentTransformer.v().transformBody(body);
					// SpecificationStmtTransformer recognizes bare InvokeStmts (value-discarding calls)
					// targeting byteback.specification.Contract's assertion(cond)/assumption(cond)/
					// invariant(cond) - the statement-level counterpart to the expression-level idiom marker
					// methods (Special.old, Contract.thrown, ...) folded earlier. It swaps each one for a
					// first-class Vimp assert/assume/invariant statement carrying the call's single argument
					// as its condition, redirecting any jumps that targeted the old unit and copying its tags
					// over so the swap-in-place is transparent to the rest of the body.
					SpecificationStmtTransformer.v().transformBody(body);
					// SpecificationExprFolder is BehaviorExprFolder's sibling for procedural bodies: same
					// ExprFolder substitution (inline a local with a single def, single use, no side
					// effects), but restricted to the condition operand of the SpecificationStmt nodes
					// (assert/assume/invariant) just created above, instead of a ReturnStmt. Contract code
					// often factors the condition into a helper local for readability - this collapses that
					// back into the statement itself, so e.g. `assert valid` (with `valid` defined by an
					// unrelated prior assignment) becomes `assert (x > 0 && y > 0)`, a self-contained
					// condition before any later pass (GuardTransformer, UnusedLocalEliminator, ...) can
					// reorder or eliminate the local it used to depend on.
					SpecificationExprFolder.v().transformBody(body);
					// By now every InvokeStmt left is a genuine Java call (idiom markers and Contract.*
					// calls were already folded away above), and InvokeAssigner promotes any of those whose
					// method returns non-void into an AssignStmt (`local = invokeExpr`) using a fresh local
					// from localGenerator, even though the Java source discarded the result. This matters
					// for CallStmtTransformer further down: it emits a genuine Boogie call statement whose
					// target list is [returnLocal, @thrown] when it sees an AssignStmt wrapping an
					// InvokeExpr, but only [@thrown] for a bare InvokeStmt - a mismatch in arity against a
					// Boogie procedure that actually has two outputs. Promoting the statement here, even
					// though the generated local ends up unused, guarantees CallStmtTransformer always sees
					// the two-target shape for value-returning calls.
					new InvokeAssigner(localGenerator).transformBody(body);

					// Runs every enabled implicit-exception check (see the checkTransformers comment above)
					// over this body. Each CheckTransformer's shared transformBody (CheckTransformer.java)
					// walks the body's units and asks the subclass's makeUnitCheck for a safety condition -
					// e.g. NullCheckTransformer returns `base != null` for any unit that dereferences a
					// field/array/instance-call base. Wherever a condition is found, it inserts, right
					// before that unit, `if (condition) goto <unit>; else { throw new <Exception>(); }` -
					// turning a JVM implicit check (null/bounds/cast/div-by-zero) into explicit control flow
					// the verifier can actually see, since Boogie has no built-in notion of the JVM silently
					// throwing. Under --strict, StrictCheckTransformer swaps that throw for `assert false`,
					// turning "what happens if this fails at runtime" into "prove this can never happen."
					for (final CheckTransformer checkTransformer : checkTransformers) {
						checkTransformer.transformBody(body);
					}

					// For every loop found via Soot's LoopFinder, inserts `assert (@thrown == unit)`
					// (the exception ghost slot is still empty) before the loop head, before the loop's
					// back-jump statement, and at every "non-exceptional" loop exit. This distinguishes, in
					// the encoding, an ordinary structural exit/re-entry (loop condition false, break) from
					// an exception-driven one handled later by GuardTransformer's guarded branches - so that
					// InvariantExpander (right after this) can rely on the loop head/back-edge/normal-exit
					// points only ever being reached via genuinely normal control flow.
					//
					// NOTE: the exit-target branch (below, gated on ThrowTargetTagMarker) reads oddly against
					// its own comment ("insert only if NOT an exceptional target") - it fires when hasTag is
					// true, not false - and ThrowTargetTagMarker is only ever .flag()-ged by GuardTransformer,
					// which runs *after* this transformer for the same body. So as written, that branch may
					// be dead code on a fresh body. Flagged for byteback's author, not yet confirmed as a bug.
					NormalLoopExitSpecifier.v().transformBody(body);
					// Implements Java's automatic exception propagation in the @thrown-based model. For
					// every unit that uses a "stateful invoke" - VimpEffectEvaluator.isStatefulInvoke: a
					// genuine InvokeExpr that is not a CallExpr, i.e. a real procedural call, as opposed to a
					// pure @Behavior call that can never throw - it inserts right after that unit:
					//   if (@thrown == unit) goto <original successor>;
					//   throw @thrown;
					// So a call site either resumes normally (the callee left @thrown at its empty sentinel)
					// or immediately re-throws whatever the callee wrote into @thrown. Runs before
					// CallStmtTransformer deliberately: isStatefulInvoke needs the call still in plain
					// InvokeExpr/InvokeStmt/AssignStmt form to recognize it, before CallStmtTransformer
					// rewrites it into the two-target `call result, @thrown := Foo(args)` shape - this guard
					// then sits right after that call, ready to consume whichever value it wrote to @thrown.
					InvokeCheckTransformer.v().transformBody(body);
					// Rewrites every remaining real call or allocation into ByteBack's uniform, multi-target
					// CallStmt (callee ref + args + target locals), the shape that encodes straight into
					// Boogie's `call x, y := Proc(args);`. Three unit shapes: (1) `x = foo(...)` where the
					// InvokeExpr is not already a CallExpr (a genuine procedural call, as opposed to an
					// @Behavior call already folded into a CallExpr) -> targets [x, @thrown]; (2) `x = new
					// Foo` (the raw-allocation half of construction in Jimple; the constructor call is a
					// separate specialinvoke unit) -> targets [x, @thrown], callee is the special NewRef
					// pseudo-procedure with the allocated type as its argument; (3) a bare InvokeStmt (only
					// void-returning calls and constructor specialinvokes are left here, since InvokeAssigner
					// already promoted every non-void discarded call to shape (1)) -> targets [@thrown] only.
					// @thrown is a target in every case, by design: it's what InvokeCheckTransformer, which
					// just ran right before this, is already set up to test and re-throw immediately after
					// each call - the two transformers are a matched pair, one wiring @thrown as a call
					// output, the other consuming it right after.
					CallStmtTransformer.v().transformBody(body);
					// The transformer that actually implements try/catch/exception-table semantics in the
					// @thrown-based encoding - everything above set up the plumbing, this compiles real throw
					// statements and trap dispatch down into ordinary guarded branches. Two passes:
					// (1) right after each catch handler's entry unit, inserts `@thrown := unit` - reaching a
					// handler means the exception was caught, so the ghost slot resets to empty, mirroring
					// the precondition ThrownAssumptionInserter set at method entry (BeforeThrownAssignment
					// TagMarker guards a handler shared by multiple traps from being reset twice).
					// (2) for every ThrowStmt (from source, or inserted earlier by CheckTransformer/
					// InvokeCheckTransformer): assigns the thrown value into @thrown (skipped if it's already
					// a re-throw of @thrown itself), then walks the traps active at that point from innermost
					// to outermost, emitting `goto handler` when the type match is statically certain (and
					// stopping there - no need to check outer traps), else `if (@thrown instanceof T) goto
					// handler;` (tagged via ThrowTargetTagMarker, the same tag NormalLoopExitSpecifier reads).
					// Falling through every trap check means no handler in this method catches it, so
					// execution just ends at a trailing YieldStmt - the exact case InvokeCheckTransformer's
					// post-call `if (@thrown == unit) ... else throw @thrown;` guard is built to pick up on
					// the caller's side. By the end, no real ThrowStmt remains: throw isn't a Vimp/Boogie
					// primitive, so everything here becomes plain assignment plus conditional/unconditional
					// branches.
					GuardTransformer.v().transformBody(body);
					// For each `invariant e;` statement inside a loop (InvariantStmt, folded earlier by
					// SpecificationStmtTransformer/SpecificationExprFolder - same idiom as assert/assume),
					// expands it into copies of the condition placed at the loop's key control-flow points:
					// before the loop head (proving it holds on first entry), after the head too when the
					// head is itself the condition test (an IfStmt) - needed because a back-edge jump lands
					// directly on the head unit, bypassing anything inserted merely "before" it - before the
					// back-jump statement (proving one iteration preserves it), and before every loop-exit
					// target. The original `invariant` unit is then removed.
					//
					// NOTE: every one of these copies is emitted as an AssertStmt (via UnitToBplEncoder this
					// always becomes a plain Boogie `assert`, never `assume` - confirmed, no tag-based special
					// casing). That's at odds with this class's own Javadoc, which documents the classic
					// cut-point scheme of `assert e` once before the loop, then `assume e` at the head and at
					// each exit (only the back-edge copy is an assert in that diagram). As implemented there's
					// no assume and no havoc of the loop-modified locals at the head, so it's not clear the
					// head/exit assertions generalize over arbitrary iterations the way the docstring
					// describes. Flagged for byteback's author, not yet confirmed as a bug.
					InvariantExpander.v().transformBody(body);
				} else {
					// @Behavior methods (Quantifiers/Bindings/Special.old/Contract.thrown and friends) are
					// never verified or called as real methods - they're idiom markers that get folded away
					// into a single expression spliced into the caller (see CallExprTransformer et al.
					// above). BehaviorExprFolder collapses the body down to that one expression by inlining
					// every single-def/single-use, side-effect-free local straight into the return statement,
					// so what started as a chain of assignments ends up as one nested expression the caller
					// can substitute in directly.
					BehaviorExprFolder.v().transformBody(body);
				}

				// A second, independent branch on BehaviorTagMarker - this one sets up heap-modeling
				// locals rather than transforming statements/expressions.
				if (BehaviorTagMarker.v().hasTag(sootMethod)) {
					// Per the ByteBack paper: a postcondition behavior q is in general a predicate over
					// just the post-state; to also refer to the pre-state via old(e), its declaration must
					// be annotated @TwoState (checked to be used only in postcondition position, and only
					// called by other @TwoState behaviors, recursively). TwoStateTagMarker is that
					// annotation's compiled-method-level marker (set earlier by ModifierTagger). Only for
					// such a behavior does OldHeapLocalInserter run: it idempotently inserts, at the start
					// of the body, a fresh `h'#: HeapType` local bound via IdentityStmt to
					// Vimp.v().newOldHeapRef() - the pre-state heap snapshot. That's what gives old(e)
					// something to read from: OldExprTransformer (run earlier) already folded old(e) calls
					// into OldExpr nodes, and OldHeapReadTransformer (scene-wide, later) redirects any heap
					// read nested inside those nodes onto this h'# local instead of the current-state heap.
					// An ordinary (non-@TwoState) behavior gets no pre-state heap local at all, mirroring
					// the paper's constraint that only @TwoState behaviors may reference a pre-state.
					if (TwoStateTagMarker.v().hasTag(sootMethod)) {
						OldHeapLocalInserter.v().transformBody(body);
					}

					// Turns the abstract ThrownRef ghost node into a genuine formal parameter of the Boogie
					// function this @Behavior method compiles to (runs for every behavior, not just
					// @TwoState ones). Inserts `e#: Throwable := @thrown` as an IdentityStmt at the body's
					// start - same shape as @this/heap identity locals - then rewrites every other use of
					// ThrownRef in the body to reference e# instead. This matters because
					// ParameterLocalFinder.findInputLocals (which builds a behavior function's parameter
					// list, via BehaviorMethodToBplEncoder.encodeInputLocals) resolves a ThrownRef input ref
					// by scanning the body for exactly this IdentityStmt shape - and PostBehaviorResolver
					// (call-site construction) includes ThrownRef among the input refs it passes as CallExpr
					// arguments. Without this, a behavior referencing Contract.thrown() (e.g. in a @Raise
					// postcondition) would have no formal parameter for the caller to bind it to.
					ThrownLocalInserter.v().transformBody(body);
					// OldHeapLocalInserter's sibling for the current-state heap: idempotently inserts
					// `h#: HeapType := @heap` as an IdentityStmt at the body's start, for every @Behavior
					// method (not gated on @TwoState). Unlike ThrownLocalInserter, it does NOT also rewrite
					// existing uses in the body - it only guarantees the identity-bound local exists. The
					// actual rewriting is done later by a separate, scene-wide pass, HeapReadTransformer
					// (MethodTransformer, runs after every body's identity locals are in place): it resolves
					// heap/oldHeap/thrown via ParameterLocalFinder.findHeapLocal/findOldHeapLocal/
					// findThrownLocal - i.e. by finding exactly these inserted identity locals - and rewrites
					// every field/array access, instanceof check, and nested behavior CallExpr in the method
					// to take them as explicit arguments (e.g. `obj.field` -> `read(heap, obj, fieldPointer)`),
					// turning Java's implicit heap dereferencing into ByteBack's explicit heap-as-parameter
					// model. So the division of labor across OldHeapLocalInserter/ThrownLocalInserter/
					// HeapLocalInserter is: each just makes sure the right formal parameter exists for
					// ParameterLocalFinder to find; HeapReadTransformer/OldHeapReadTransformer (scene-wide,
					// later) do the actual threading of those parameters through every heap-touching
					// expression.
					HeapLocalInserter.v().transformBody(body);
				} else {
					// Procedural-method counterpart to the heap-parameter setup above: about the frame
					// condition (what heap locations a method may write to), not parameter plumbing.
					// FrameConditionFinder scans every def-box (assignment target) in the body, collects
					// every FieldRef/ArrayRef being written to, and stores that inferred write set as an
					// InferredFramesTag on the body.
					FrameConditionFinder.v().transformBody(body);
					// FrameConditionValidator re-walks the same def-boxes and checks each field/array write
					// against an "allowed" set: empty, if the method is @Pure (so any heap write at all in a
					// @Pure method's body throws a TransformationException, "not in the method's frame");
					// otherwise, exactly the set FrameConditionFinder just computed from this same body with
					// nothing running in between - so for a non-pure method the check always passes; its only
					// real bite is the @Pure case.
					//
					// The InferredFramesTag itself is later consumed by ProceduralMethodToBplEncoder, but
					// only its presence (hasTag), not the specific ref set: it decides whether to emit a
					// coarse `modifies #H` (the whole global heap) plus a `heap.succeeds(old(#H), #H)`
					// monotonicity postcondition, not a precise per-field/array frame clause. So the inferred
					// write set's only real consumer right now is the @Pure-emptiness check above.
					FrameConditionValidator.v().transformBody(body);
				}

				// Cleanup
				UnusedLocalEliminator.v().transform(body);
				LocalNameStandardizer.v().transform(body);

				vimpWriter.println(body);
			}
		}

		vimpWriter.close();

		// Enforces behavioral subtyping (Liskov substitution) for contracts across the class hierarchy:
		// precondition weakening, postcondition strengthening, and invariant accumulation on overrides.
		// Processes classes in topological order (every supertype before its subtypes, via
		// topologicalSort) so a subclass always sees its parents' already-fully-propagated tags.
		//
		// Class invariants: for each supertype, a non-@InvariantOnly class just merges the parent's
		// InvariantsTag/InvariantMethodsTag conditions into its own (accumulation - a subclass invariant
		// must also satisfy every ancestor's). An @InvariantOnly class (invariant declared independently,
		// not meant to auto-merge) instead gets a synthetic, bodyless SootMethod ("inv?strengthening")
		// with PreconditionsTag = its own invariant and PostconditionsTag = the parent's invariant - a
		// standalone proof obligation ("assuming my invariant, prove the parent's too") that later
		// compiles to an ordinary Boogie requires/ensures procedure with no real code, verified like any
		// other method.
		//
		// Method preconditions (Liskov rule: parent precondition ==> child precondition, so an override
		// can only get weaker): @RequireOnly overrides (independently declared) get the same synthetic-
		// method trick - a "?weakening" proof-obligation method with requires = parent's precondition,
		// ensures = child's precondition. Otherwise weakenPreconditions ORs the child's precondition with
		// every parent precondition, guaranteeing weakening syntactically with no separate proof; with no
		// precondition of its own, the child just inherits the parent's.
		//
		// Method postconditions: symmetric, for strengthening (child must imply everything the parent
		// promised). Default: strengthenPostconditions concatenates parent + child conditions (their
		// conjunction). @EnsureOnly: a "?strengthening" proof-obligation method with requires = (child's
		// own postconditions ANDed together), ensures = (child postconditions) ==> (parent postconditions).
		ConditionsTagPropagator.v().transformScene(scene);
		// Where ConditionsTagPropagator built up *what* each class's invariant is (merged/checked across
		// the hierarchy into InvariantsTag/InvariantMethodsTag), this turns "class C has invariant I" into
		// concrete pre/postcondition obligations on every method whose signature touches a type that
		// carries one - the standard object-invariant discipline. For every reference-typed parameter and
		// (non-static) @this whose static type has an InvariantMethodsTag, it instantiates the invariant
		// as a concrete CallExpr applied to that value (e.g. `I(param0)`, `I(@this)`) and adds it to BOTH
		// the method's PreassumptionsTag (freely assumed true on entry - the caller's job to have ensured
		// it) and its PostconditionsTag (the method must guarantee it still holds on exit). The return
		// value gets the same treatment but only as a postcondition, guarded by
		// `(@thrown == unit) ==> I(returnValue)` - the invariant is only owed if the method actually
		// returned normally, since an exceptional exit leaves the return slot meaningless.
		InvariantInstantiator.v().transformScene(scene);

		final var hierarchyAxiomTagger = new HierarchyAxiomTagger(scene.getActiveHierarchy());

		// Three scene-wide, per-class passes. HeapReadTransformer/OldHeapReadTransformer are the passes
		// mentioned back at HeapLocalInserter/OldHeapLocalInserter: they thread the heap/old-heap/thrown
		// identity locals those inserters set up through every heap-touching expression in a @Behavior
		// method's body (field/array reads, instanceof, nested behavior calls), now that every method's
		// identity locals and inherited contracts are in place scene-wide.
		//
		// HierarchyAxiomTagger builds, per class, the AxiomsTag later encoded as Boogie `axiom`
		// declarations that give the verifier an explicit model of Java's class/interface hierarchy
		// (ByteBack represents runtime types via its own TypeConstant/extends relation, not Boogie's own
		// type system). Two kinds of facts: (1) a ground fact `extends(ClassType, SuperType)` for each of
		// the class's immediate supertypes (superclass + directly-implemented interfaces), building up the
		// hierarchy graph edge by edge across all classes; (2) for every pair of a class's direct
		// subclasses, two `forall` axioms asserting they're mutually exclusive branches (`extends(t1,
		// SubType1) ==> !extends(t1, SubType2)` and the symmetric case) - encoding Java's single-
		// inheritance exclusivity, needed so the verifier can conclude `x instanceof B ==> !(x instanceof
		// C)` for sibling classes B/C, not just fail to disprove it. That second rule skips interfaces
		// (Java interfaces support multiple inheritance, so sibling-exclusivity would be unsound there) and
		// java.lang.Object (its direct-subclass set is essentially every top-level class, so pairwise
		// axioms there would blow up combinatorially for little benefit, given every non-Object class
		// already gets this treatment against its own siblings).
		for (final SootClass sootClass : scene.getClasses()) {
			HeapReadTransformer.v().transformClass(sootClass);
			OldHeapReadTransformer.v().transformClass(sootClass);
			hierarchyAxiomTagger.transformClass(sootClass);;
		}

		if (bplEnabled) {
			try (final Printer printer = new Printer(outputPath.toString())) {
				new SceneToBplEncoder(printer).encodeScene(scene);
			}
		}

		if (chcEnabled) {
			final int chcExitCode = encodeChc(scene, getChcOutputPath());

			if (chcExitCode != 0) {
				return chcExitCode;
			}
		}

		final long endTime = System.currentTimeMillis();

		System.out.println("Conversion completed in " + (endTime - startTime) + "ms");
		System.out.println();

		return 0;
	}

	public static void main(final String... args) throws Exception {
		// Thread.sleep(10000L); // For attaching visualvm.
		int exitCode = new CommandLine(new Main()).execute(args);
		System.exit(exitCode);
	}

}
