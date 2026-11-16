import byteback.specification.*;
import byteback.specification.Contract.Behavior;
import byteback.specification.Contract.Require;
import byteback.specification.Contract.Ensure;
import byteback.specification.Contract.TwoState;

import static byteback.specification.Operators.*;


public class IntegerLoopOverClassLength
{
    public static void main(String[] args)
    {
        int x = 0;
        int y = 0;
        int n = args.length;

        while (x < n)
        {
            Contract.invariant(lte(x, n));
            Contract.invariant(eq(y, 2 * x));

            x += 1;
            y += 2;
        }

        Contract.assertion(neq(x + y,5));
    }
}
