import byteback.specification.*;
import byteback.specification.Contract.Behavior;
import byteback.specification.Contract.Require;
import byteback.specification.Contract.Ensure;
import byteback.specification.Contract.TwoState;

import static byteback.specification.Operators.*;


public class ArrayAccess
{
    public static void main(String[] args)
    {
        int[] arr = new int[20];

        arr[0] = 10;
        arr[15] = -10;

        Contract.assertion(eq(arr[15], -10));
    }
}
