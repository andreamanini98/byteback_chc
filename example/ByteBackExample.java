import byteback.specification.*;
import byteback.specification.Contract.Behavior;
import byteback.specification.Contract.Require;
import byteback.specification.Contract.Ensure;
import byteback.specification.Contract.TwoState;

import static byteback.specification.Operators.*;

public class ByteBackExample
{
    @Behavior
    public static boolean positive_arguments(int a, int b)
    {
        return gte(a, 0) & gte(b, 0);
    }

    @Behavior
    public static boolean positive_return(int a, int b, int returns)
    {
        return gte(returns, 0);
    }

    @Require("positive_arguments")   // a >= 0 && b >= 0
    @Ensure("positive_return")       // returns >= 0
    public static int positive_sum(int a, int b)
    {
        return a + b;
    }

    public static void main(String[] args)
    {
        int[] arr = new int[10];

        for (int i = 0; i < arr.length; i++)
            arr[i] = (i + 7) - 3;

        int res = 0;

        for (int i = 0; i < arr.length; i++)
            res = positive_sum(res, arr[i]);

        Contract.assertion(gte(res, 0));
    }
}