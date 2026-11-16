import byteback.specification.*;
import byteback.specification.Contract.Behavior;
import byteback.specification.Contract.Require;
import byteback.specification.Contract.Ensure;
import byteback.specification.Contract.TwoState;

import static byteback.specification.Operators.*;

public class TranslationFailure
{
    public static void main(String[] args)
    {
        String s = null;
        s.length();
    }
}
