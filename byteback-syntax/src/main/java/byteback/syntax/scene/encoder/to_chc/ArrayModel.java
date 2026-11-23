package byteback.syntax.scene.encoder.to_chc;

import soot.Local;
import soot.Value;
import soot.jimple.ArrayRef;
import soot.jimple.NewArrayExpr;

/**
 * How array contents are represented. The heap part (object, type, length, null and bounds checks)
 * is the same for every model; the contents differ:
 *
 * - SplitArrayModel (implemented): one SMT array per array local, as in the reference encoding;
 *   fast, but sound only if arrays cannot be aliased (checked by OwnershipAnalysis);
 * - MapArrayModel (future): global maps from addresses to contents; alias-safe.
 */
public interface ArrayModel {

	/** Result of a state-changing array operation: its checks and the state after it. */
	record Effect(Translation translation, State target) {
	}

	String description();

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

	/** x = y, with x and y array locals (or y null). */
	State copy(Local target, Value source, State state, ValueToChcTranslator translator);

}
