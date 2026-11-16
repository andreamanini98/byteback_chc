import byteback.specification.*;
import byteback.specification.Contract.Behavior;
import byteback.specification.Contract.Require;
import byteback.specification.Contract.Ensure;
import byteback.specification.Contract.TwoState;

import static byteback.specification.Operators.*;
import static byteback.specification.Special.old;


public class NonLinearArithmetic
{
    static int count = 0;

    @Behavior
    public static boolean ordered(int i, int j)
    {
        return lte(i, j);
    }

    @TwoState
    @Behavior
    public static boolean in_range_and_count_unchanged(int i, int j, int returns)
    {
        return lte(i, returns) & lte(returns, j) & eq(count, old(count));
    }

    @Require("ordered")
    @Ensure("in_range_and_count_unchanged")
    private static int mid(int i, int j)
    {
        assert (i <= j);
        int m;
        for (m = j; m - i > j - m; m--)
        {
            Contract.invariant(lte(i, m) & lte(m, j));
        }
        return m;
    }


    @Behavior
    public static boolean array_is_not_null(int arr[], int n)
    {
        return neq(arr, null);
    }

    @TwoState
    @Behavior
    public static boolean count_grows_at_most_by_length(int arr[], int n, int returns)
    {
        return lte(count, old(count) + arr.length);
    }

    @Require("array_is_not_null")
    @Ensure("count_grows_at_most_by_length")
    public static int BinarySearch(int arr[], int n)
    {
        int fst = 0;
        int lst = arr.length - 1;
        int mid = -1;
        while (fst <= lst)
        {
            // Every counted iteration shrinks [fst, lst] by at least one element.
            Contract.invariant(lte(0, fst) & lte(fst, lst + 1) & lt(lst, arr.length));
            Contract.invariant(lte(count - old(count) + (lst - fst + 1), arr.length));
            //mid = (fst + lst) / 2;
            mid = mid(fst, lst);
            if (arr[mid] < n)
                fst = mid + 1;
            else if (arr[mid] == n)
                break;
            else lst = mid - 1;
            count++;
        }
        return mid;
    }


    @Behavior
    public static boolean count_is_zero(String args[])
    {
        return eq(count, 0);
    }

    // Funziona senza try...catch

    @Require("count_is_zero")
    public static void main(String args[])
    {
        try
        {
            if (args.length >= 2)
            {
                int n = 8;
                int arr[] = new int[12 - 1];
                for (int i = 1; i < 12; i++)
                {
                    Contract.invariant(eq(count, 0));
                    arr[i - 1] = i;
                }
                int res = BinarySearch(arr, n);
                System.out.println(res);
                Contract.assertion(lte(count, arr.length + 1));
                // what we actually want to prove: assert (count <= Math.log(arr.length) + 1);
            }
        } catch (Exception e)
        {
        }
    }
}
