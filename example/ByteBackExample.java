import byteback.specification.*;
import byteback.specification.Contract.Behavior;
import byteback.specification.Contract.Require;
import byteback.specification.Contract.Ensure;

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

//        #   Vimp unit                              rule(s)                          goal(s)
//        --  -------------------------------------  -------------------------------  ----------------------
//        0  assume <<@thrown> == unit>              not thr -> 1
//        1  r1 := @parameter0: String[]             -> 2
//        2  r0 = newarray (int)[10]                 10 >= 0; alloc; e := const 0 -> 3  10 < 0
//        3  i5 = 0                                  i5 := 0 -> 4
//        4  label1: assert <<@thrown> == unit>      not thr -> 5                     thr
//        5  $i0 = lengthof r0                       len n; $i0 := n -> 6             not arr?         (a)
//        6  $z1 = i5 >= $i0                         $z1 := (>= i5 $i0) -> 7
//        7  if $z1 goto label2                      $z1 -> 13;  not $z1 -> 8
//        8  $i3 = i5 + 7                            $i3 := (+ i5 7) -> 9
//        9  $i4 = $i3 - 3                           $i4 := (- $i3 3) -> 10
//        10  r0[i5] = $i4                           len n; 0 <= i5 < n;              not arr?         (a)
//                                                   e := (store e i5 $i4) -> 11      not 0 <= i5 < n  (b)
//        11  i5 = i5 + 1                            i5 := (+ i5 1) -> 12
//        12  assert <<@thrown> == unit>             not thr -> 12'                   thr
//        12' goto label1                            -> 4
//        13  label2: i5 = 0                         i5 := 0 -> 14
//        14  i6 = 0                                 i6 := 0 -> 15
//        15  label3: assert <<@thrown> == unit>     not thr -> 16                    thr
//        16  $i1 = lengthof r0                      len n; $i1 := n -> 17            not arr?         (a)
//        17  $z2 = i6 >= $i1                        $z2 := (>= i6 $i1) -> 18
//        18  if $z2 goto label5                     $z2 -> 26;  not $z2 -> 19
//        19  $i2 = r0[i6]                           len n; 0 <= i6 < n;              not arr?         (a)
//                                                   $i2 := (select e i6) -> 20       not 0 <= i6 < n  (b)
//        20  call i5, @thrown :=                    positive_arguments(h, i5, $i2);  not @Require     (c)
//              (positive_sum i5 $i2)                i5 := (+ i5 $i2) -> 21           not @Ensure      (d)
//        21  if <@thrown> == unit goto label4       not thr -> 23;  thr -> 22
//        22  yield                                  -> main_exit
//        23  label4: i6 = i6 + 1                    i6 := (+ i6 1) -> 24
//        24  assert <<@thrown> == unit>             not thr -> 25                    thr
//        25  goto label3                            -> 15
//        26  label5: assert <(gte i5 0)>            i5 >= 0 -> 27                    not (>= i5 0)    (e)
//        27  yield                                  -> main_exit