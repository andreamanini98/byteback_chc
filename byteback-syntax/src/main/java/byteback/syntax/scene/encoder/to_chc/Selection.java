package byteback.syntax.scene.encoder.to_chc;

import java.util.List;
import java.util.Set;

import soot.SootMethod;

/**
 * What is encoded: the entry methods, the procedures reachable from them (entries first) and the
 * behaviors they use (callees before callers, since a define-fun must precede its uses).
 *
 * @param recursive the procedures that can (directly or indirectly) call themselves: they keep a
 *                  single shared summary, all the others can be copied per call site
 */
public record Selection(List<SootMethod> entries, List<SootMethod> procedures, List<SootMethod> behaviors,
		Set<SootMethod> recursive) {

	public Selection {
		entries = List.copyOf(entries);
		procedures = List.copyOf(procedures);
		behaviors = List.copyOf(behaviors);
		recursive = Set.copyOf(recursive);
	}

}
