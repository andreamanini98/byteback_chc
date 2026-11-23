import byteback.specification.Contract;

import static byteback.specification.Operators.eq;

public class TempTest
{
    public static void main(String[] args)
    {
        int i = 3;

        Contract.assertion(eq(i, 3));
    }
}
