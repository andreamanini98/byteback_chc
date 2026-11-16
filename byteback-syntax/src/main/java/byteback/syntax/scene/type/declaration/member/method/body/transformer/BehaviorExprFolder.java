package byteback.syntax.scene.type.declaration.member.method.body.transformer;

import byteback.common.function.Lazy;
import byteback.syntax.scene.type.declaration.member.method.tag.BehaviorTagMarker;
import soot.Body;
import soot.Unit;
import soot.ValueBox;
import soot.jimple.ReturnStmt;

/**
 * Folds the expressions in a behavior method.
 *
 * <p>A {@code @Behavior} method (e.g. the {@code Quantifiers}/{@code Bindings}/{@code Special.old}/
 * {@code Contract.thrown} idiom methods) is never verified or invoked as a real call: earlier
 * transformers fold calls to it into a single expression that gets spliced into the caller. For that
 * to work, the method's body must first be reducible to one expression - so this folder restricts
 * {@link ExprFolder}'s general substitution to the {@link ReturnStmt}'s operand only, inlining every
 * eligible local (single def, single use, no side effects) straight into the returned value instead of
 * anywhere in the body. The result is a nested expression tree hanging off the return, ready to be lifted
 * out and dropped into the call site.
 *
 * @author paganma
 */
public class BehaviorExprFolder extends ExprFolder {

	private static final Lazy<BehaviorExprFolder> INSTANCE = Lazy.from(BehaviorExprFolder::new);

	public static BehaviorExprFolder v() {
		return INSTANCE.get();
	}

	@Override
	public void transformBody(final Body body) {
		if (BehaviorTagMarker.v().hasTag(body.getMethod())) {
			super.transformBody(body);
		}
	}

	/**
	 * Restricts substitution to the {@link ReturnStmt}'s operand: only the value being returned gets
	 * locals inlined into it, everywhere else in the body is left alone. This is what forces the whole
	 * method down into a single expression tree on the return, which is the shape the caller-side fold
	 * needs to lift the behavior method's body out and splice it in.
	 */
	@Override
	public boolean canSubstituteUse(final Unit unit, final ValueBox valueBox) {
		return unit instanceof ReturnStmt;
	}

}
