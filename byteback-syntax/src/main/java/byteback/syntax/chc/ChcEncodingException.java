package byteback.syntax.chc;

/**
 * Thrown by the CHC encoder when the program uses constructs the backend does not support. The
 * encoder throws it before printing anything, so no partial (and possibly unsound) encoding is
 * ever written. The diagnostics list every problem found.
 */
public class ChcEncodingException extends RuntimeException {

	private final transient ChcDiagnostics diagnostics;

	public ChcEncodingException(final ChcDiagnostics diagnostics) {
		super("The program cannot be encoded as CHCs (see the diagnostics)");
		this.diagnostics = diagnostics;
	}

	public ChcDiagnostics getDiagnostics() {
		return diagnostics;
	}

}
