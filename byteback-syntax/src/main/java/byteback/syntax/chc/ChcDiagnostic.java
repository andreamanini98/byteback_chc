package byteback.syntax.chc;

import java.util.Locale;

import byteback.syntax.tag.LocationTag;
import byteback.syntax.tag.LocationTagReader;
import soot.SootMethod;
import soot.Unit;
import soot.tagkit.Host;

/**
 * An error or warning of the CHC backend, with its source position.
 *
 * Codes: U01 unsupported types and members (library classes, static fields, instanceof, abstract
 * allocation), U02 string or class constants, U03 exceptions, U04 call to a method without body,
 * U05 float/double, U06 integer bit operations / variable shifts, U07 unsupported array use, U08
 * quantifier position, U09 old(...), U10 aliasing (split model forced but unsafe) or array access
 * in a specification, U11 other construct, U12 recursive behavior, U13 instance call that an
 * override could intercept (virtual dispatch). Warning codes (W01 unbounded integers, W02 ignored
 * assumption) are reserved by the plan but not emitted yet: the same information is written in
 * the header of the generated file.
 *
 * @param unitIndex index of the unit in its body (the k of the predicate name "...@k"), or -1
 */
public record ChcDiagnostic(Severity severity, String code, String message, SootMethod method, Unit unit,
		int unitIndex) {

	public enum Severity {
		ERROR, WARNING
	}

	/**
	 * Source line of a unit or method: ByteBack's LocationTag if present, otherwise Soot's line
	 * number tag (javac -g), otherwise -1.
	 */
	public static int line(final Host host) {
		final LocationTag location = LocationTagReader.v().get(host).orElse(LocationTag.defaultV());

		if (location.getLine() != LocationTag.DEFAULT_LINE) {
			return location.getLine();
		}

		return host.getJavaSourceStartLineNumber();
	}

	/**
	 * "Class:line: error: [code] message", then the method signature and the Vimp unit, e.g.
	 * <pre>
	 * AliasCall:-1: error: [U10] array passed to set (aliasing ... split model)
	 *     in &lt;AliasCall: void main(java.lang.String[])&gt;, Vimp unit #3: (set r0)
	 * </pre>
	 */
	public String format() {
		int line = unit != null ? line(unit) : -1;

		if (line < 0 && method != null) {
			line = line(method);
		}

		final String path = method != null ? method.getDeclaringClass().getName() : LocationTag.DEFAULT_PATH;
		final var builder = new StringBuilder();
		builder.append(path).append(':').append(line).append(": ")
				.append(severity.name().toLowerCase(Locale.ROOT)).append(": [").append(code).append("] ")
				.append(message);

		if (method != null) {
			builder.append("\n    in ").append(method.getSignature());
		}

		if (unit != null) {
			builder.append(", Vimp unit #").append(unitIndex).append(": ").append(unit);
		}

		return builder.toString();
	}

}
