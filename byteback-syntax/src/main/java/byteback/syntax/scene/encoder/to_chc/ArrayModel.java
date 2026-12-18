package byteback.syntax.scene.encoder.to_chc;

import java.util.List;

import soot.Local;
import soot.Value;
import soot.jimple.ArrayRef;
import soot.jimple.NewArrayExpr;

/**
 * How array contents are represented. The heap part (object, type, length, null and bounds checks)
 * is the same for every model (AbstractArrayModel); the contents differ:
 *
 * - SplitArrayModel: one SMT array per array local, as in the reference encoding; fast, but sound
 *   only if arrays cannot be aliased (OwnershipAnalysis decides);
 * - MapArrayModel: global maps from addresses to contents (MI, MB, MR); alias-safe, and the only
 *   model supporting arrays of arrays (multidimensional arrays) and arrays stored in objects.
 *
 * SceneToChcEncoder picks the model (--chc-array-model auto|split|map) before the state layouts
 * are built, because the model decides which state components exist: per-local contents
 * (contentsComponent) or global maps (globalComponents, which then flow through calls like the
 * heap).
 */
public interface ArrayModel {

	/** Result of a state-changing array operation: its checks and the state after it. */
	record Effect(Translation translation, State target) {
	}

	/** One line for the header of the output ("array model: ..."). */
	String description();

	/**
	 * Components shared by all methods (added to GlobalLayout, so they appear in every predicate
	 * and in the entry/exit summaries): none for the split model, the contents maps for the map
	 * model.
	 */
	List<StateComponent> globalComponents();

	/** The contents component of an array local, or null if the model keeps no per-local contents. */
	StateComponent contentsComponent(Local local, String rawName);

	/** lengthof base, with the null obligation. */
	Translation length(Value base, ValueToChcTranslator translator);

	/** base[index], with null and bounds obligations. */
	Translation read(Value base, Value index, ValueToChcTranslator translator);

	/** base[index] = value */
	Effect write(ArrayRef target, Value value, State state, ValueToChcTranslator translator);

	/** x = newarray (T)[size] */
	Effect allocate(Local target, NewArrayExpr expression, State state, ValueToChcTranslator translator);

	/**
	 * x = y with x an array local: y is an array local or null (both models), or any array value
	 * such as a row m[i] or a field p.f (map model only; the split model never sees them because
	 * OwnershipAnalysis forces the map model for such programs).
	 */
	Effect copy(Local target, Value source, State state, ValueToChcTranslator translator);

}
