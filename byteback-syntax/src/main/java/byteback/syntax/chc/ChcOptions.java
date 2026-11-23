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
 */
public record ChcOptions(List<String> userClasses, List<String> entryMethods, IntMode intMode) {

	public enum IntMode {
		/** Mathematical integers: unsound on programs that overflow. */
		UNBOUNDED,
		/** Mathematical integers plus a goal for every operation that could overflow (default). */
		CHECKED,
		/** Exact two's complement wrap-around (adds a mod to every operation). */
		WRAP
	}

	public ChcOptions {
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

}
