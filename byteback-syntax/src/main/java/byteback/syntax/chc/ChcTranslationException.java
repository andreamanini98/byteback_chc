package byteback.syntax.chc;

/**
 * Internal error of the CHC backend: a construct reached a translator although the support
 * checker should have rejected it, or a clause was built inconsistently (e.g. wrong argument
 * sorts). It indicates a bug and is never caught to produce partial output.
 */
public class ChcTranslationException extends RuntimeException {

	public ChcTranslationException(final String message) {
		super(message);
	}

}
