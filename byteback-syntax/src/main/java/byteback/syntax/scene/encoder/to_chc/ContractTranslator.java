package byteback.syntax.scene.encoder.to_chc;

import java.util.ArrayList;
import java.util.List;
import java.util.Optional;

import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.scene.type.declaration.member.method.body.value.box.tag.FreeTagMarker;
import byteback.syntax.scene.type.declaration.member.method.tag.ConditionsTag;
import byteback.syntax.scene.type.declaration.member.method.tag.PostconditionsTagAccessor;
import byteback.syntax.scene.type.declaration.member.method.tag.PreconditionsTagAccessor;
import soot.SootMethod;
import soot.Value;
import soot.ValueBox;

/**
 * Pre- and postconditions of a procedure (PreconditionsTag / PostconditionsTag), as ByteBack's
 * Boogie encoder emits them in requires / ensures.
 *
 * Free conditions (FreeTagMarker, "free requires/ensures" in Boogie) and the pre/post assumption
 * tags are ignored: dropping an assumption is sound (it can only cause false alarms), whereas
 * assuming a free precondition at a callee's entry would silently cut off the caller's paths in
 * the whole-program encoding.
 */
public final class ContractTranslator {

	private ContractTranslator() {
	}

	/** The checked (non-free) preconditions of a method: @Require behaviors applied to its inputs. */
	public static List<Value> preconditions(final SootMethod method) {
		return checkedConditions(PreconditionsTagAccessor.v().get(method));
	}

	/** The checked (non-free) postconditions of a method: @Ensure behaviors, may use @return. */
	public static List<Value> postconditions(final SootMethod method) {
		return checkedConditions(PostconditionsTagAccessor.v().get(method));
	}

	private static List<Value> checkedConditions(final Optional<? extends ConditionsTag> tag) {
		final var conditions = new ArrayList<Value>();

		tag.ifPresent((conditionsTag) -> {
			for (final ValueBox box : conditionsTag.getConditionBoxes()) {
				if (!FreeTagMarker.v().hasTag(box)) {
					conditions.add(box.getValue());
				}
			}
		});

		return conditions;
	}

	/**
	 * Translates conditions as obligations of the given kind (in order), so that each becomes a
	 * goal assuming the previous ones, and all hold on the continuing path.
	 */
	public static Translation asObligations(final List<Value> conditions, final ValueToChcTranslator translator,
			final String kind) {
		// The term of the result is unused (null): only its guards and obligations matter.
		Translation result = Translation.of(null);

		for (final Value condition : conditions) {
			final Translation translation = translator.coerce(translator.translate(condition), SmtSort.BOOL);
			// Obligations inside specifications (e.g. a division) follow ByteBack's semantics of
			// specifications (total functions), so only the guards are kept.
			result = Translation.combine(null, result, new Translation(null, translation.guards(), List.of()))
					.withObligation(translation.term(), kind);
		}

		return result;
	}

}
