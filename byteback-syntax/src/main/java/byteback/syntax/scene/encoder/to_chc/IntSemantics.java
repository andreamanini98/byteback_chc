package byteback.syntax.scene.encoder.to_chc;

import java.math.BigInteger;
import java.util.List;

import byteback.syntax.chc.ChcOptions;
import byteback.syntax.chc.ChcSystem;
import byteback.syntax.chc.DefineFun;
import byteback.syntax.chc.smt.Smt;
import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;
import soot.ByteType;
import soot.CharType;
import soot.IntType;
import soot.LongType;
import soot.ShortType;
import soot.Type;

/**
 * How Java integer arithmetic is encoded. The three modes differ only in what happens to the
 * result of an operation that can overflow:
 *
 * - UNBOUNDED: nothing (mathematical integers; unsound on overflowing programs);
 * - CHECKED: an "overflow" obligation (goal) that the result is in the range of its type; if no
 *   overflow goal is reachable, Int arithmetic and Java arithmetic coincide;
 * - WRAP: the result is wrapped into the range (exact two's complement, but adds a mod).
 *
 * In every mode: division and remainder by zero are obligations ("div0"), and narrowing casts are
 * exact (wrap), because Java casts never fail.
 */
public abstract class IntSemantics {

	private static final SmtTerm.Var X = new SmtTerm.Var("x", SmtSort.INT);

	private static final SmtTerm.Var Y = new SmtTerm.Var("y", SmtSort.INT);

	/** Java's / truncates towards zero; SMT-LIB div does not for negative dividends. */
	static final DefineFun JAVA_DIV = new DefineFun("java_div", List.of(X, Y), SmtSort.INT,
			Smt.ite(Smt.ge(X, Smt.ZERO), Smt.div(X, Y), Smt.neg(Smt.div(Smt.neg(X), Y))),
			"Java integer division (truncates towards zero)");

	/** Java's % has the sign of the dividend; SMT-LIB mod is always non-negative. */
	static final DefineFun JAVA_REM = new DefineFun("java_rem", List.of(X, Y), SmtSort.INT,
			Smt.ite(Smt.ge(X, Smt.ZERO), Smt.mod(X, Y), Smt.neg(Smt.mod(Smt.neg(X), Y))),
			"Java integer remainder (sign of the dividend)");

	protected final ChcSystem system;

	protected IntSemantics(final ChcSystem system) {
		this.system = system;
	}

	/**
	 * The strategy for the given mode. The system is needed because java_div / java_rem are added
	 * to it (as define-funs) the first time a division or remainder is translated.
	 */
	public static IntSemantics of(final ChcOptions.IntMode mode, final ChcSystem system) {
		return switch (mode) {
			case UNBOUNDED -> new Unbounded(system);
			case CHECKED -> new Checked(system);
			case WRAP -> new Wrap(system);
		};
	}

	/** One line for the header of the generated file. */
	public abstract String description();

	/**
	 * What happens to the result of an operation of type t that may overflow: the only point
	 * where the three modes differ (returns the term plus, in checked mode, an obligation).
	 */
	protected abstract Translation result(Type type, SmtTerm term);

	/** Facts that hold for an input of type t (e.g. parameters of entry methods). */
	public abstract SmtTerm range(Type type, SmtTerm x);

	// The arithmetic operations: "type" is the Java type of the operation (from
	// VimpTypeInterpreter); a and b are already-translated Int terms.

	public Translation add(final Type type, final SmtTerm a, final SmtTerm b) {
		return result(type, Smt.add(a, b));
	}

	public Translation sub(final Type type, final SmtTerm a, final SmtTerm b) {
		return result(type, Smt.sub(a, b));
	}

	public Translation mul(final Type type, final SmtTerm a, final SmtTerm b) {
		return result(type, Smt.mul(a, b));
	}

	public Translation neg(final Type type, final SmtTerm a) {
		return result(type, Smt.neg(a));
	}

	/** a / b: obligation "div0" (b != 0) first, then the result handling of the mode. */
	public Translation div(final Type type, final SmtTerm a, final SmtTerm b) {
		system.addFunction(JAVA_DIV);
		final Translation divisor = Translation.of(a).withObligation(Smt.distinct(b, Smt.ZERO), "div0");
		// MIN / -1 overflows: covered by the result check / wrap.
		final Translation quotient = result(type, Smt.app(JAVA_DIV.name(), SmtSort.INT, a, b));

		return Translation.combine(quotient.term(), divisor, quotient);
	}

	/** a % b: obligation "div0"; the remainder is always in range, so no overflow handling. */
	public Translation rem(final Type type, final SmtTerm a, final SmtTerm b) {
		system.addFunction(JAVA_REM);

		return Translation.of(Smt.app(JAVA_REM.name(), SmtSort.INT, a, b))
				.withObligation(Smt.distinct(b, Smt.ZERO), "div0");
	}

	/** x << k, with k the shift distance already reduced modulo 32 / 64. */
	public Translation shl(final Type type, final SmtTerm x, final int k) {
		return result(type, Smt.mul(x, Smt.intConst(BigInteger.ONE.shiftLeft(k))));
	}

	/** x >> k: floor division by 2^k (SMT div rounds down for a positive divisor, like Java's >>). */
	public Translation shr(final Type type, final SmtTerm x, final int k) {
		return Translation.of(Smt.div(x, Smt.intConst(BigInteger.ONE.shiftLeft(k))));
	}

	/** Narrowing conversion to the given type: always exact (two's complement wrap). */
	public SmtTerm narrow(final Type to, final SmtTerm x) {
		if (to instanceof ByteType) {
			return wrap(x, BigInteger.ONE.shiftLeft(8), BigInteger.ONE.shiftLeft(7));
		}

		if (to instanceof ShortType) {
			return wrap(x, BigInteger.ONE.shiftLeft(16), BigInteger.ONE.shiftLeft(15));
		}

		if (to instanceof CharType) {
			return Smt.mod(x, Smt.intConst(BigInteger.ONE.shiftLeft(16)));
		}

		if (to instanceof IntType) {
			return wrap(x, BigInteger.ONE.shiftLeft(32), BigInteger.ONE.shiftLeft(31));
		}

		if (to instanceof LongType) {
			return wrap(x, BigInteger.ONE.shiftLeft(64), BigInteger.ONE.shiftLeft(63));
		}

		return x;
	}

	/**
	 * ((x + offset) mod modulus) - offset: maps x into [-offset, modulus - offset), e.g. for int
	 * (modulus 2^32, offset 2^31) 2147483648 becomes -2147483648, as in Java.
	 */
	protected static SmtTerm wrap(final SmtTerm x, final BigInteger modulus, final BigInteger offset) {
		return Smt.sub(Smt.mod(Smt.add(x, Smt.intConst(offset)), Smt.intConst(modulus)), Smt.intConst(offset));
	}

	/** (and (<= MIN x) (<= x MAX)) for the range of the given Java type (int if unknown). */
	protected static SmtTerm inRange(final Type type, final SmtTerm x) {
		final BigInteger min;
		final BigInteger max;

		if (type instanceof LongType) {
			min = BigInteger.valueOf(Long.MIN_VALUE);
			max = BigInteger.valueOf(Long.MAX_VALUE);
		} else if (type instanceof ByteType) {
			min = BigInteger.valueOf(Byte.MIN_VALUE);
			max = BigInteger.valueOf(Byte.MAX_VALUE);
		} else if (type instanceof ShortType) {
			min = BigInteger.valueOf(Short.MIN_VALUE);
			max = BigInteger.valueOf(Short.MAX_VALUE);
		} else if (type instanceof CharType) {
			min = BigInteger.ZERO;
			max = BigInteger.valueOf(Character.MAX_VALUE);
		} else {
			min = BigInteger.valueOf(Integer.MIN_VALUE);
			max = BigInteger.valueOf(Integer.MAX_VALUE);
		}

		return Smt.and(Smt.le(Smt.intConst(min), x), Smt.le(x, Smt.intConst(max)));
	}

	/** Arithmetic is performed in long or int (javac promotes byte, short and char to int). */
	protected static Type machineType(final Type type) {
		return type instanceof LongType ? LongType.v() : IntType.v();
	}

	/** Mathematical integers, no checks; inputs are unconstrained. Used for specifications too. */
	public static final class Unbounded extends IntSemantics {

		Unbounded(final ChcSystem system) {
			super(system);
		}

		@Override
		public String description() {
			return "unbounded (mathematical integers, overflow is NOT modelled)";
		}

		@Override
		protected Translation result(final Type type, final SmtTerm term) {
			return Translation.of(term);
		}

		@Override
		public SmtTerm range(final Type type, final SmtTerm x) {
			return Smt.TRUE;
		}

	}

	/**
	 * Mathematical integers plus an "overflow" goal per operation; inputs of entry methods are
	 * assumed in range. If no overflow goal is reachable, the result equals Java's.
	 */
	public static final class Checked extends IntSemantics {

		Checked(final ChcSystem system) {
			super(system);
		}

		@Override
		public String description() {
			return "checked (mathematical integers, every possible overflow is a goal)";
		}

		@Override
		protected Translation result(final Type type, final SmtTerm term) {
			return Translation.of(term).withObligation(inRange(machineType(type), term), "overflow");
		}

		@Override
		public SmtTerm range(final Type type, final SmtTerm x) {
			return ChcTypes.isIntegral(type) ? inRange(type, x) : Smt.TRUE;
		}

	}

	/** Exact Java semantics: every result is wrapped into its range (one mod per operation). */
	public static final class Wrap extends IntSemantics {

		Wrap(final ChcSystem system) {
			super(system);
		}

		@Override
		public String description() {
			return "wrap (exact two's complement arithmetic)";
		}

		@Override
		protected Translation result(final Type type, final SmtTerm term) {
			return Translation.of(narrow(machineType(type), term));
		}

		@Override
		public SmtTerm range(final Type type, final SmtTerm x) {
			return ChcTypes.isIntegral(type) ? inRange(type, x) : Smt.TRUE;
		}

	}

}
