package byteback.syntax.scene.encoder.to_chc;

import byteback.syntax.chc.smt.SmtSort;
import byteback.syntax.chc.smt.SmtTerm;

/**
 * One slot of the program state of a method, i.e. one argument of its per-unit predicates.
 *
 * @param name the SMT symbol of the slot (also the name of its clause variable)
 * @param key  the Local for LOCAL / LOCAL_CONTENTS, the Integer index for PARAMETER, the global
 *             component for GLOBAL_IN, null otherwise
 */
public record StateComponent(String name, SmtSort sort, Kind kind, Object key) {

	public enum Kind {
		/** The heap (shared by all methods, flows through calls). */
		HEAP,
		/** Value of a global component at method entry (needed by the exit summary). */
		GLOBAL_IN,
		/** "An exception was thrown" (exception objects are out of scope). */
		THROWN,
		/** The return value. */
		RETURN,
		/** Value of a parameter at entry (never written: postconditions refer to it). */
		PARAMETER,
		/** A local variable. */
		LOCAL,
		/** Contents of an array local (split array model). */
		LOCAL_CONTENTS
	}

	public SmtTerm.Var var() {
		return new SmtTerm.Var(name, sort);
	}

}
