import byteback.specification.*;
import byteback.specification.Contract.Behavior;
import byteback.specification.Contract.Require;
import byteback.specification.Contract.Ensure;
import byteback.specification.Contract.TwoState;

import static byteback.specification.Operators.*;


// Multidimensional arrays unsupported by ByteBack.

public class MultidimensionalArrayUnsound
{
    public static void main(String[] args)
    {
        int a[][] = new int[4][4];

        Contract.assertion(eq(a[1], null));
    }
}
