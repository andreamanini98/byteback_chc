package byteback.syntax.scene.encoder.to_chc;

import java.util.List;

import byteback.syntax.chc.ChcDiagnostics;
import byteback.syntax.scene.type.HeapType;
import byteback.syntax.scene.type.declaration.member.method.analysis.ParameterLocalFinder;
import byteback.syntax.scene.type.declaration.member.method.body.Vimp;
import byteback.syntax.scene.type.declaration.member.method.body.unit.AssertStmt;
import byteback.syntax.scene.type.declaration.member.method.body.unit.AssumeStmt;
import byteback.syntax.scene.type.declaration.member.method.body.unit.CallStmt;
import byteback.syntax.scene.type.declaration.member.method.body.unit.InvariantStmt;
import byteback.syntax.scene.type.declaration.member.method.body.unit.YieldStmt;
import byteback.syntax.scene.type.declaration.member.method.body.value.CallExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.ConditionalExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.ExistsExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.ForallExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.HeapRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.ImpliesExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.LogicConstant;
import byteback.syntax.scene.type.declaration.member.method.body.value.OldExpr;
import byteback.syntax.scene.type.declaration.member.method.body.value.OldHeapRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.ReturnRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.ThrownRef;
import byteback.syntax.scene.type.declaration.member.method.body.value.UnitConstant;
import byteback.syntax.scene.type.declaration.member.method.body.value.analyzer.VimpTypeInterpreter;
import byteback.syntax.scene.type.declaration.member.method.body.value.TypeConstant;
import byteback.syntax.scene.type.declaration.member.method.reference.ExternalRef;
import byteback.syntax.scene.type.declaration.member.method.reference.NewRef;
import byteback.syntax.scene.type.declaration.member.method.tag.BehaviorTagMarker;
import byteback.syntax.scene.type.declaration.member.method.tag.PreludeTagAccessor;
import soot.ArrayType;
import soot.DoubleType;
import soot.FloatType;
import soot.Local;
import soot.RefType;
import soot.Scene;
import soot.SootClass;
import soot.SootField;
import soot.SootMethod;
import soot.Type;
import soot.Unit;
import soot.Value;
import soot.jimple.AndExpr;
import soot.jimple.ArrayRef;
import soot.jimple.AssignStmt;
import soot.jimple.BinopExpr;
import soot.jimple.CastExpr;
import soot.jimple.ClassConstant;
import soot.jimple.CmpExpr;
import soot.jimple.CmpgExpr;
import soot.jimple.CmplExpr;
import soot.jimple.ConditionExpr;
import soot.jimple.DoubleConstant;
import soot.jimple.EqExpr;
import soot.jimple.FloatConstant;
import soot.jimple.GotoStmt;
import soot.jimple.IdentityStmt;
import soot.jimple.IfStmt;
import soot.jimple.InstanceFieldRef;
import soot.jimple.InstanceOfExpr;
import soot.jimple.IntConstant;
import soot.jimple.InvokeExpr;
import soot.jimple.LengthExpr;
import soot.jimple.LongConstant;
import soot.jimple.NeExpr;
import soot.jimple.NegExpr;
import soot.jimple.NewArrayExpr;
import soot.jimple.NewExpr;
import soot.jimple.NewMultiArrayExpr;
import soot.jimple.NullConstant;
import soot.jimple.OrExpr;
import soot.jimple.ParameterRef;
import soot.jimple.ShlExpr;
import soot.jimple.ShrExpr;
import soot.jimple.StaticFieldRef;
import soot.jimple.StringConstant;
import soot.jimple.ThisRef;
import soot.jimple.ThrowStmt;
import soot.jimple.UshrExpr;
import soot.jimple.XorExpr;
import soot.jimple.AddExpr;
import soot.jimple.SubExpr;
import soot.jimple.MulExpr;
import soot.jimple.DivExpr;
import soot.jimple.RemExpr;

/**
 * Guarantees that everything reaching the translators can be translated, and reports every
 * unsupported construct at once (diagnostics), before anything is written. Silently skipping a
 * statement would make the encoding unsound.
 *
 * The accepted set mirrors the cases of ValueToChcTranslator and UnitToChcTranslator; when a
 * construct is added to a translator, it must be added here too. The translators throw
 * ChcTranslationException as a second line of defence.
 */
public class ChcSupportChecker {

	/** Where a value occurs: the same construct can be fine in one position and not in another. */
	private enum Position {
		/** Procedural code. */
		PLAIN,
		/** The condition of an assert: a top-level forall is allowed. */
		ASSERTED,
		/** Behaviors and contracts: no array element accesses (split model), no quantifiers. */
		SPECIFICATION
	}

	/** The place a diagnostic refers to. */
	private record Site(SootMethod method, Unit unit, int index) {
	}

	private final ChcDiagnostics diagnostics;

	public ChcSupportChecker(final ChcDiagnostics diagnostics) {
		this.diagnostics = diagnostics;
	}

	/** Checks every selected procedure (signature, units, contracts) and behavior. */
	public void check(final Selection selection) {
		for (final SootMethod method : selection.procedures()) {
			checkProcedure(method);
		}

		for (final SootMethod behavior : selection.behaviors()) {
			checkBehavior(behavior);
		}
	}

	/**
	 * Hint for U04. ByteBack converts to Vimp only the classes given with -c, so a method of another
	 * class of the program has no body here: the fix is to add that class with -c. Library classes
	 * (java.*, javax.*, ...), abstract and native methods have no usable body at all.
	 */
	private static String missingClassHint(final SootMethod method) {
		final SootClass owner = method.getDeclaringClass();

		if (method.isAbstract() || method.isNative()) {
			return " (abstract or native methods cannot be encoded)";
		}

		if (owner.isJavaLibraryClass()) {
			return " (library methods cannot be encoded)";
		}

		return " (if " + owner.getName() + " is part of your program, add -c " + owner.getName() + ")";
	}

	private void error(final String code, final String message, final Site site) {
		diagnostics.error(code, message, site.method(), site.unit(), site.index());
	}

	/**
	 * A procedure: static, or an instance method of a user class (milestone C); no try/catch;
	 * supported parameter/return types, units, contracts. Returning an array is accepted: whether
	 * it aliases is decided by OwnershipAnalysis, which then selects the map array model.
	 */
	private void checkProcedure(final SootMethod method) {
		final var site = new Site(method, null, -1);

		if (!method.isStatic() && !ChcTypes.isUserClass(method.getDeclaringClass())) {
			error("U01", "instance methods of " + method.getDeclaringClass().getName() + " are not supported", site);
		}

		if (!method.getActiveBody().getTraps().isEmpty()) {
			error("U03", "try/catch is not supported", site);
		}

		for (final Type type : method.getParameterTypes()) {
			checkType(type, site);
		}

		if (!(method.getReturnType() instanceof soot.VoidType)) {
			checkType(method.getReturnType(), site);
		}

		int index = 0;

		for (final Unit unit : method.getActiveBody().getUnits()) {
			checkUnit(new Site(method, unit, index++), unit);
		}

		for (final Value condition : ContractTranslator.preconditions(method)) {
			checkValue(condition, Position.SPECIFICATION, site);
		}

		for (final Value condition : ContractTranslator.postconditions(method)) {
			checkValue(condition, Position.SPECIFICATION, site);
		}
	}

	/** A behavior: supported input/result types and a formula valid in SPECIFICATION position. */
	private void checkBehavior(final SootMethod behavior) {
		final var site = new Site(behavior, null, -1);

		for (final Local input : ParameterLocalFinder.v().findInputLocals(behavior)) {
			if (!(input.getType() instanceof HeapType)) {
				checkType(input.getType(), site);
			}
		}

		checkType(behavior.getReturnType(), site);
		checkValue(BehaviorToChcTranslator.returnedValue(behavior), Position.SPECIFICATION, site);
	}

	/**
	 * Types that can be held in a variable: boolean, integral types, arrays of any dimension
	 * (milestone C: multidimensional arrays are encoded by the map array model), and objects of
	 * user classes. Arrays of other element types (String[] args) are accepted as opaque values:
	 * their length can be read, their elements cannot (checkArrayAccess).
	 */
	private void checkType(final Type type, final Site site) {
		if (type instanceof FloatType || type instanceof DoubleType) {
			error("U05", "float and double are not supported", site);
		} else if (type instanceof final ArrayType arrayType) {
			if (arrayType.baseType instanceof FloatType || arrayType.baseType instanceof DoubleType) {
				error("U05", "float and double are not supported (" + type + ")", site);
			}
		} else if (!ChcTypes.isScalar(type) && !ChcTypes.isUserClassType(type)) {
			error("U01", "type " + type + " is not supported (only boolean, integral types, arrays and classes"
					+ " of the analysed program)", site);
		}
	}

	/**
	 * An instance field p.f: not static (static fields are not supported yet, plan step 16), of an
	 * encodable type (fields of other types are not part of the heap object, see HeapTypes).
	 */
	private void checkField(final SootField field, final Site site) {
		if (field.isStatic()) {
			error("U01", "static fields are not supported yet (" + field.getName() + ")", site);
		} else if (!ChcTypes.isUserClass(field.getDeclaringClass())) {
			error("U01", "fields of " + field.getDeclaringClass().getName() + " are not supported", site);
		} else if (!ChcTypes.isEncodable(field.getType())) {
			error("U01", "field " + field.getName() + " of unsupported type " + field.getType(), site);
		}
	}

	/** One unit: the same cases as UnitToChcTranslator.translate, anything else is an error. */
	private void checkUnit(final Site site, final Unit unit) {
		if (unit instanceof final IdentityStmt identity) {
			if (identity.getRightOp() instanceof ThisRef || identity.getRightOp() instanceof ParameterRef) {
				checkType(identity.getLeftOp().getType(), site);
			} else {
				error("U11", "unsupported identity statement", site);
			}

			return;
		}

		if (unit instanceof final AssignStmt assign) {
			checkAssign(site, assign);
			return;
		}

		if (unit instanceof final AssertStmt assertStmt) {
			checkValue(assertStmt.getCondition(), Position.ASSERTED, site);
			return;
		}

		if (unit instanceof final AssumeStmt assume) {
			checkValue(assume.getCondition(), Position.PLAIN, site);
			return;
		}

		if (unit instanceof InvariantStmt) {
			error("U11", "loop invariant statements are not supported", site);
			return;
		}

		if (unit instanceof final IfStmt ifStmt) {
			checkValue(ifStmt.getCondition(), Position.PLAIN, site);
			return;
		}

		if (unit instanceof GotoStmt || unit instanceof YieldStmt) {
			return;
		}

		if (unit instanceof final CallStmt call) {
			checkCall(site, call);
			return;
		}

		if (unit instanceof ThrowStmt) {
			error("U03", "throwing exceptions is not supported", site);
			return;
		}

		error("U11", "unsupported statement " + unit.getClass().getSimpleName(), site);
	}

	/** Assignments: the same target cases as UnitToChcTranslator.translateAssign. */
	private void checkAssign(final Site site, final AssignStmt assign) {
		final Value left = assign.getLeftOp();
		final Value right = Vimp.v().unnest(assign.getRightOp());

		if (left instanceof final Local local) {
			checkType(local.getType(), site);

			if (right instanceof final NewArrayExpr newArray) {
				checkType(newArray.getType(), site);
				checkValue(newArray.getSize(), Position.PLAIN, site);
			} else if (right instanceof final NewMultiArrayExpr newMultiArray) {
				checkType(newMultiArray.getBaseType(), site);

				for (final Value size : newMultiArray.getSizes()) {
					checkValue(size, Position.PLAIN, site);
				}
			} else if (right instanceof NewExpr) {
				// "new C" is a CallStmt (NewRef) after CallStmtTransformer; a plain NewExpr is unexpected.
				error("U11", "unexpected allocation " + right, site);
			} else if (local.getType() instanceof ArrayType) {
				// An array value: a local, null, a row m[i], a field p.f, or a cast.
				if (right instanceof Local || right instanceof NullConstant || right instanceof CastExpr
						|| HeapAccess.asArrayRead(right).isPresent() || HeapAccess.asFieldRead(right).isPresent()) {
					checkValue(right, Position.PLAIN, site);
				} else {
					error("U07", "array value obtained from " + right.getClass().getSimpleName(), site);
				}
			} else {
				checkValue(right, Position.PLAIN, site);
			}
		} else if (left instanceof ReturnRef) {
			checkValue(right, Position.PLAIN, site);
		} else if (left instanceof ThrownRef) {
			if (!(right instanceof UnitConstant)) {
				error("U03", "throwing exceptions is not supported", site);
			}
		} else if (left instanceof final ArrayRef arrayRef) {
			checkArrayAccess(arrayRef.getBase(), arrayRef.getIndex(), Position.PLAIN, site);
			checkValue(right, Position.PLAIN, site);
		} else if (left instanceof final InstanceFieldRef fieldRef) {
			checkField(fieldRef.getField(), site);
			checkValue(fieldRef.getBase(), Position.PLAIN, site);
			checkValue(right, Position.PLAIN, site);
		} else if (left instanceof StaticFieldRef) {
			error("U01", "static fields are not supported yet", site);
		} else {
			error("U11", "unsupported assignment target " + left.getClass().getSimpleName(), site);
		}
	}

	/**
	 * A procedural call: a method with a body (encoded too, through its summaries), static or an
	 * instance method of a user class; java.lang.Object.<init>() (a no-op); or "new C" (NewRef)
	 * of a concrete user class. Instance calls are resolved statically, so a call that an
	 * override in a subclass could intercept is rejected (U13).
	 */
	private void checkCall(final Site site, final CallStmt call) {
		final InvokeExpr invoke = call.getInvokeExpr();

		if (invoke.getMethodRef() instanceof NewRef) {
			checkNew(site, invoke);
			return;
		}

		if (invoke.getMethodRef() instanceof ExternalRef) {
			error("U11", "ByteBack helper '" + invoke.getMethodRef().getName() + "' is not supported", site);
			return;
		}

		final SootMethod callee = invoke.getMethod();

		if (UnitToChcTranslator.isObjectConstructor(callee)) {
			return;
		}

		if (!callee.isStatic() && !ChcTypes.isUserClass(callee.getDeclaringClass())) {
			error("U01", "call to the instance method " + callee.getSignature() + " of a library class", site);
		} else if (!callee.isStatic() && overrideOf(callee) != null) {
			error("U13", "call to " + callee.getSignature() + " may dispatch to the override in "
					+ overrideOf(callee).getName() + " (virtual dispatch is not supported)", site);
		} else if (!callee.hasActiveBody()) {
			error("U04", "call to " + callee.getSignature() + ", which has no body"
					+ missingClassHint(callee), site);
		} else if (BehaviorTagMarker.v().hasTag(callee)) {
			error("U11", "procedural call to the behavior " + callee.getSignature(), site);
		}

		for (final Value target : call.getTargets()) {
			if (target instanceof final Local local) {
				checkType(local.getType(), site);
			} else if (!(target instanceof ThrownRef)) {
				error("U11", "unsupported call target " + target, site);
			}
		}

		for (final Value argument : invoke.getArgs()) {
			checkValue(argument, Position.PLAIN, site);
		}
	}

	/**
	 * "new C" (Vimp "call x, @thrown := (new @C)"): C must be a concrete user class (it gets a heap
	 * kind, HeapClassKind).
	 */
	private void checkNew(final Site site, final InvokeExpr invoke) {
		if (invoke.getArgCount() != 1 || !(invoke.getArg(0) instanceof final TypeConstant constant)
				|| !ChcTypes.isUserClassType(constant.type)) {
			error("U01", "allocation of " + (invoke.getArgCount() == 1 ? invoke.getArg(0) : "?")
					+ " (only classes of the analysed program can be instantiated)", site);
			return;
		}

		final SootClass sootClass = ((RefType) constant.type).getSootClass();

		if (sootClass.isAbstract() || sootClass.isInterface()) {
			error("U01", "allocation of the abstract class " + sootClass.getName(), site);
		}
	}

	/**
	 * A user subclass of the callee's class that overrides it, or null. Static methods, private
	 * methods and constructors are never dispatched virtually.
	 */
	private static SootClass overrideOf(final SootMethod callee) {
		if (callee.isStatic() || callee.isPrivate() || callee.isConstructor()) {
			return null;
		}

		for (final SootClass candidate : List.copyOf(Scene.v().getClasses())) {
			if (ChcTypes.isUserClass(candidate) && !candidate.equals(callee.getDeclaringClass())
					&& HeapTypes.isSubclass(candidate, callee.getDeclaringClass())
					&& candidate.declaresMethod(callee.getSubSignature())) {
				return candidate;
			}
		}

		return null;
	}

	/**
	 * An element access a[i]: a must be a local of an array type whose elements are encodable
	 * (scalars, arrays, objects of user classes), and not in a specification: behaviors and contracts
	 * do not receive the array contents (split model: per-local components; map model: the maps).
	 */
	private void checkArrayAccess(final Value base, final Value index, final Position position, final Site site) {
		final Value unnested = Vimp.v().unnest(base);

		if (position == Position.SPECIFICATION) {
			error("U10", "array element access in a behavior or contract is not supported (specifications do not"
					+ " receive the array contents)", site);
		} else if (!(unnested instanceof Local) || !(unnested.getType() instanceof final ArrayType arrayType)
				|| !ChcTypes.isEncodable(arrayType.getElementType())) {
			error("U07", "element access on " + unnested.getType() + " (elements of type "
					+ (unnested.getType() instanceof final ArrayType t ? t.getElementType() : "?") + " are not supported)",
					site);
		}

		checkValue(index, position, site);
	}

	private void checkOperandTypes(final BinopExpr expr, final Site site) {
		for (final Value operand : List.of(expr.getOp1(), expr.getOp2())) {
			final Type type = VimpTypeInterpreter.v().typeOf(operand);

			if (type instanceof FloatType || type instanceof DoubleType) {
				error("U05", "float and double are not supported", site);
			}
		}
	}

	/**
	 * A value, recursively: the accepted cases mirror ValueToChcTranslator.translate. Only the
	 * outermost operator of an assert keeps the ASSERTED position (a forall is allowed there);
	 * sub-values are checked in PLAIN (or SPECIFICATION) position.
	 */
	private void checkValue(final Value original, final Position position, final Site site) {
		final Value value = Vimp.v().unnest(original);

		final var read = HeapAccess.asArrayRead(value);

		if (read.isPresent()) {
			checkArrayAccess(read.get().base(), read.get().index(), position, site);
			return;
		}

		// p.f (store.read(heap, p, FieldPointer(f)) after HeapReadTransformer). Allowed in every
		// position: specifications receive the heap, which holds the objects' fields.
		final var fieldRead = HeapAccess.asFieldRead(value);

		if (fieldRead.isPresent()) {
			if (fieldRead.get().base() == null) {
				error("U01", "static fields are not supported yet (" + fieldRead.get().field().getName() + ")", site);
			} else {
				checkField(fieldRead.get().field(), site);
				checkValue(fieldRead.get().base(), position == Position.ASSERTED ? Position.PLAIN : position, site);
			}

			return;
		}

		if (value instanceof final ForallExpr forall) {
			if (position != Position.ASSERTED) {
				error("U08", "quantifiers are only supported as the outermost operator of an assert", site);
				return;
			}

			for (final Local binding : forall.getBindings()) {
				if (!ChcTypes.isScalar(binding.getType())) {
					error("U08", "quantified variable of type " + binding.getType(), site);
				}
			}

			checkValue(forall.getValue(), Position.PLAIN, site);
			return;
		}

		final Position inner = position == Position.ASSERTED ? Position.PLAIN : position;

		if (value instanceof ExistsExpr) {
			error("U08", "exists is not supported", site);
		} else if (value instanceof OldExpr || value instanceof OldHeapRef) {
			error("U09", "old(...) is not supported", site);
		} else if (value instanceof StringConstant || value instanceof ClassConstant) {
			error("U02", "string and class constants are not supported", site);
		} else if (value instanceof FloatConstant || value instanceof DoubleConstant
				|| value instanceof CmplExpr || value instanceof CmpgExpr) {
			error("U05", "float and double are not supported", site);
		} else if (value instanceof InstanceOfExpr) {
			error("U01", "instanceof is not supported", site);
		} else if (value instanceof NewExpr) {
			error("U11", "unexpected allocation " + value, site);
		} else if (value instanceof ThisRef) {
			// supported: the receiver of an instance method
		} else if (value instanceof final Local local) {
			if (!(local.getType() instanceof HeapType)) {
				checkType(local.getType(), site);
			}
		} else if (value instanceof ParameterRef || value instanceof ReturnRef || value instanceof HeapRef
				|| value instanceof IntConstant || value instanceof LongConstant || value instanceof LogicConstant
				|| value instanceof NullConstant) {
			// supported leaves
		} else if (value instanceof final LengthExpr length) {
			final Value base = Vimp.v().unnest(length.getOp());

			if (!(HeapAccess.staticType(base) instanceof ArrayType)) {
				error("U07", "length of " + HeapAccess.staticType(base), site);
			}

			checkValue(base, inner, site);
		} else if ((value instanceof EqExpr || value instanceof NeExpr)
				&& ValueToChcTranslator.isThrownCheck((BinopExpr) value)) {
			// @thrown == unit
		} else if (value instanceof final CastExpr cast) {
			checkType(cast.getCastType(), site);
			checkValue(cast.getOp(), inner, site);
		} else if (value instanceof ShlExpr || value instanceof ShrExpr) {
			final BinopExpr shift = (BinopExpr) value;

			if (!(Vimp.v().unnest(shift.getOp2()) instanceof IntConstant)) {
				error("U06", "shift by a non-constant distance", site);
			}

			checkValue(shift.getOp1(), inner, site);
		} else if (value instanceof UshrExpr) {
			error("U06", "unsigned shift (>>>) is not supported", site);
		} else if (value instanceof AndExpr || value instanceof OrExpr || value instanceof XorExpr) {
			final BinopExpr expr = (BinopExpr) value;

			if (!(VimpTypeInterpreter.v().typeOf(expr) instanceof soot.BooleanType)) {
				error("U06", "integer bit operations (&, |, ^) are not supported", site);
			}

			checkValue(expr.getOp1(), inner, site);
			checkValue(expr.getOp2(), inner, site);
		} else if (value instanceof AddExpr || value instanceof SubExpr || value instanceof MulExpr
				|| value instanceof DivExpr || value instanceof RemExpr || value instanceof CmpExpr
				|| value instanceof ConditionExpr || value instanceof ImpliesExpr) {
			final BinopExpr expr = (BinopExpr) value;
			checkOperandTypes(expr, site);
			checkValue(expr.getOp1(), inner, site);
			checkValue(expr.getOp2(), inner, site);
		} else if (value instanceof final NegExpr neg) {
			checkType(VimpTypeInterpreter.v().typeOf(neg.getOp()), site);
			checkValue(neg.getOp(), inner, site);
		} else if (value instanceof final ConditionalExpr conditional) {
			checkValue(conditional.getOp1(), inner, site);
			checkValue(conditional.getOp2(), inner, site);
			checkValue(conditional.getOp3(), inner, site);
		} else if (value instanceof final CallExpr call) {
			checkCallExpr(call, inner, site);
		} else {
			error("U11", "unsupported value " + value + " (" + value.getClass().getSimpleName() + ")", site);
		}
	}

	/** A call inside an expression: a BBLib operator (not on reals) or a behavior with a body. */
	private void checkCallExpr(final CallExpr call, final Position position, final Site site) {
		if (call.getMethodRef() instanceof ExternalRef) {
			error("U11", "unsupported ByteBack helper '" + call.getMethodRef().getName() + "'", site);
			return;
		}

		final SootMethod method = call.getMethod();
		final var prelude = PreludeTagAccessor.v().get(method);

		if (prelude.isPresent()) {
			if (prelude.get().getDefinitionSymbol().startsWith("real.")) {
				error("U05", "float and double are not supported", site);
			}
		} else if (!BehaviorTagMarker.v().hasTag(method)) {
			error("U11", "call to " + method.getSignature() + " inside an expression", site);
		} else if (!method.hasActiveBody()) {
			error("U04", "behavior " + method.getSignature() + " has no body" + missingClassHint(method),
					site);
		}

		for (final Value argument : call.getArgs()) {
			checkValue(argument, position, site);
		}
	}

}
