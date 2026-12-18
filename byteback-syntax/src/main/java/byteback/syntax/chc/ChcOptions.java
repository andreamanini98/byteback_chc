package byteback.syntax.chc;

import java.util.Arrays;
import java.util.List;
import java.util.Locale;

/**
 * The command-line choices for the CHC backend.
 *
 * @param userClasses  the classes given with -c; entry methods are searched in them
 * @param entryMethods names of the entry methods (default: main)
 * @param intMode      how Java integer arithmetic is encoded
 * @param arrayModel   how array contents are encoded (default: AUTO)
 * @param inlineCalls  give each call of a non-recursive method its own copy of the callee's
 *                     clauses (default: true; see MethodSummary)
 */
public record ChcOptions(List<String> userClasses, List<String> entryMethods, IntMode intMode,
		ArrayModelChoice arrayModel, boolean inlineCalls) {

	public enum IntMode {
		/** Mathematical integers: unsound on programs that overflow. */
		UNBOUNDED,
		/** Mathematical integers plus a goal for every operation that could overflow (default). */
		CHECKED,
		/** Exact two's complement wrap-around (adds a mod to every operation). */
		WRAP
	}

	/**
	 * Which array model encodes the contents of arrays (see ArrayModel). The split model is
	 * faster for the solver but only sound without aliasing; the map model is always sound.
	 */
	public enum ArrayModelChoice {
		/** Split if OwnershipAnalysis proves that no array can be aliased, map otherwise (default). */
		AUTO,
		/** Always split; programs where arrays may be aliased are rejected (U10). */
		SPLIT,
		/** Always map (global maps from addresses to contents; alias-safe). */
		MAP
	}

	public ChcOptions(final List<String> userClasses, final List<String> entryMethods, final IntMode intMode) {
		this(userClasses, entryMethods, intMode, ArrayModelChoice.AUTO, true);
	}

	public ChcOptions {
		arrayModel = arrayModel == null ? ArrayModelChoice.AUTO : arrayModel;
		userClasses = List.copyOf(userClasses);
		entryMethods = entryMethods == null || entryMethods.isEmpty() ? List.of("main") : List.copyOf(entryMethods);
	}

	/**
	 * Parses the value of --chc-int-semantics (case-insensitive). Throws an
	 * IllegalArgumentException whose message lists the allowed values; Main reports it as a
	 * command-line error before any Soot work is done.
	 */
	public static IntMode parseIntMode(final String value) {
		try {
			return IntMode.valueOf(value.toUpperCase(Locale.ROOT));
		} catch (final IllegalArgumentException exception) {
			throw new IllegalArgumentException("invalid integer semantics '" + value + "', expected one of "
					+ Arrays.toString(IntMode.values()).toLowerCase(Locale.ROOT));
		}
	}

	/** Parses the value of --chc-array-model (case-insensitive), like {@link #parseIntMode}. */
	public static ArrayModelChoice parseArrayModel(final String value) {
		try {
			return ArrayModelChoice.valueOf(value.toUpperCase(Locale.ROOT));
		} catch (final IllegalArgumentException exception) {
			throw new IllegalArgumentException("invalid array model '" + value + "', expected one of "
					+ Arrays.toString(ArrayModelChoice.values()).toLowerCase(Locale.ROOT));
		}
	}

}
