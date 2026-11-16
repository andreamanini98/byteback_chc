import byteback.specification.*;
import byteback.specification.Contract.Behavior;
import byteback.specification.Contract.Require;
import byteback.specification.Contract.Ensure;
import byteback.specification.Contract.TwoState;

import static byteback.specification.Operators.*;


abstract class IntList
{
    protected int _sz;

    abstract int hd();

    abstract void setHd(int hd);

    abstract IntList tl();

    int sz()
    {
        return _sz;
    }
}

class Nil extends IntList
{
    Nil()
    {
        _sz = 0;
    }

    int hd()
    {
        throw new RuntimeException("hd() called on Nil");
    }

    void setHd(int hd)
    {
        throw new RuntimeException("setHd() called on Nil");
    }

    IntList tl()
    {
        throw new RuntimeException("tl() called on Nil");
    }
}

class Cons extends IntList
{
    int _hd;
    IntList _tl;

    @Behavior
    public boolean positive_argument(int a)
    {
        return gte(a, 0);
    }

    @Behavior
    public boolean equal_hd(int a)
    {
        return eq(a, _hd);
    }

    Cons(int a)
    {
        _hd = a;
        _tl = new Nil();
        _sz = 1;
    }

    int hd()
    {
        return _hd;
    }

    @Require("positive_argument")
    @Ensure("equal_hd")
    void setHd(int hd)
    {
        _hd = hd;
    }

    IntList tl()
    {
        return _tl;
    }

    Cons(int hd, IntList tl)
    {
        _hd = hd;
        _tl = tl;
        _sz = 1 + tl.sz();
    }
}

class Main
{
    public static void main(String[] args)
    {
        IntList l = new Cons(42, new Nil());
        l.setHd(l.hd() + 1);
        Contract.assertion(eq(l.hd(), 43));
    }
}