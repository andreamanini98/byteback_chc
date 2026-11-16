import byteback.specification.*;
import byteback.specification.Contract.Behavior;
import byteback.specification.Contract.Require;
import byteback.specification.Contract.Ensure;
import byteback.specification.Contract.TwoState;

import static byteback.specification.Operators.*;

public class MyIntegerClass
{

    private static class MyInteger
    {
        public int value;
    }

    public static void main(String[] args)
    {
        MyInteger i = new MyInteger();
        i.value = 1;

        for (int j = 0; j < 1000; j++)
        {
            Contract.invariant(and(eq(i.value, j + 1), lte(j, 1000)));
            i.value++;
        }

        Contract.assertion(lt(i.value, 1100));
    }
}

