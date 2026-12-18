package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.regex.Pattern;

import soot.ArrayType;
import soot.SootMethod;
import soot.Type;

/**
 * Turns Java/Vimp names into legal, unique SMT symbols. Every symbol of the output is built here,
 * so a declaration and its uses can never disagree.
 *
 * Conventions:
 * - methods use the naming scheme of the Boogie encoder (MethodToBplEncoder.encodeMethodName), so
 *   the .smt2 and .bpl outputs can be read side by side; they contain '#', hence are quoted;
 * - system state variables start with '%' (heap, thrown flag, parameters, helper variables):
 *   '%' cannot occur in Java or Jimple local names, so they never clash with locals;
 * - locals keep their Vimp name, unless it clashes with a reserved word or a generated function
 *   (e.g. a local named "len"), in which case "!v" is appended;
 * - heap kinds of user classes (HeapTypes) are named C_<class>, O_C_<class>, getC_<class> and
 *   their fields <class>.<field>: the "C_" prefix is reserved and locals never contain '.', so
 *   they cannot clash with locals either.
 */
public final class ChcNames {

	/** SMT-LIB simple symbols, without '@' and '.' at the start (reserved) and without '#'. */
	private static final Pattern SIMPLE = Pattern.compile("[A-Za-z~!$%^&*_+=<>?/\\-][A-Za-z0-9~!$%^&*_+=<>.?/\\-]*");

	private static final Set<String> RESERVED = Set.of("true", "false", "and", "or", "not", "xor", "ite", "distinct",
			"select", "store", "forall", "exists", "let", "assert", "Int", "Bool", "Array", "Heap", "Addr", "Range",
			"Object", "O_Empty", "div", "mod", "abs", "as", "const", "par", "_", "!", "=>");

	private static final List<String> RESERVED_PREFIXES = List.of("len", "get", "O_", "is-", "java_", "heap.", "Arr", "C_");

	private ChcNames() {
	}

	/**
	 * A legal SMT symbol for the given text: unchanged if it is a simple symbol and not reserved,
	 * otherwise quoted with |...| (characters that cannot be quoted, '|' and '\', become '_').
	 */
	public static String symbol(final String raw) {
		if (SIMPLE.matcher(raw).matches() && !RESERVED.contains(raw)) {
			return raw;
		}

		return "|" + raw.replace("|", "_").replace("\\", "_") + "|";
	}

	/**
	 * Same scheme as MethodToBplEncoder.encodeMethodName, without back-quotes:
	 * "Class.name#returnType#paramType1#...#", with '<' '>' of constructors replaced and array
	 * types written with one '$' per dimension, e.g. ByteBackExample.positive_sum#int#int#int#.
	 * The result is raw text (not yet a legal symbol).
	 */
	public static String method(final SootMethod method) {
		final var builder = new StringBuilder();
		builder.append(method.getDeclaringClass().getName()).append('.');
		builder.append(method.getName().replace("<", "?LT?").replace(">", "?GT?").replace(" ", "?"));
		builder.append('#');

		final var types = new ArrayList<Type>();
		types.add(method.getReturnType());
		types.addAll(method.getParameterTypes());

		for (int i = 0; i < types.size(); i++) {
			if (i > 0) {
				builder.append('#');
			}

			final Type type = types.get(i);

			if (type instanceof final ArrayType arrayType) {
				builder.append(arrayType.baseType).append("$".repeat(arrayType.numDimensions));
			} else {
				builder.append(type);
			}
		}

		return builder.append('#').toString();
	}

	/**
	 * The raw name of one copy of a method: the method name for its own translation (copy ""),
	 * "Class.m#...#[3]" for the copy inlined at one call site (UnitToChcTranslator).
	 */
	public static String method(final SootMethod method, final String copy) {
		return copy.isEmpty() ? method(method) : method(method) + "[" + copy + "]";
	}

	/** Predicate of the program point before Vimp unit number index: "|Class.m#...#@index|". */
	public static String unitPredicate(final SootMethod method, final String copy, final int index) {
		return symbol(method(method, copy) + "@" + index);
	}

	/** Entry summary predicate of a procedure (states in which it is called). */
	public static String entryPredicate(final SootMethod method) {
		return symbol(method(method) + "@entry");
	}

	/** Exit summary predicate of a procedure (its input/output relation). */
	public static String exitPredicate(final SootMethod method) {
		return symbol(method(method) + "@exit");
	}

	/** Name of the define-fun of a @Behavior method (same text as its Boogie function). */
	public static String behavior(final SootMethod method) {
		return symbol(method(method));
	}

	/** Name of the state variable of a local. */
	public static String local(final String localName) {
		for (final String prefix : RESERVED_PREFIXES) {
			if (localName.startsWith(prefix)) {
				return symbol(localName + "!v");
			}
		}

		return RESERVED.contains(localName) ? symbol(localName + "!v") : symbol(localName);
	}

	/** Name of a system variable (heap, thrown flag, parameter, helper): never clashes with a local. */
	public static String system(final String name) {
		return symbol("%" + name);
	}

}
