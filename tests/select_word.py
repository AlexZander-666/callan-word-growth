"""Equivalent early rejection for the word formula in direct.py. No tree state."""
from direct import LEAF, records, tops, legal, desc, left, breadth, mark, extra, consistent

def possible(prefix,rest,required,k,source,step,j):
    """Only necessary conditions for completing the single tentative output prefix."""
    x=prefix[-1]
    ascend=len(prefix)>1 and prefix[-2]<x
    if ascend!=(x in required):
        return False
    if rest:
        # The new low letter would witness a forbidden pattern with the remaining maximum.
        if any(x<s<t<max(rest) for s,t in zip(prefix,prefix[1:])):
            return False
        # These and only these prefix letters are records in every completion.
        fixed=records(prefix+(min(rest),))-1
        if not fixed+1<=k<=fixed+len(rest):
            return False
    elif records(prefix)!=k:
        return False
    if len(prefix)==1 or ascend:
        return True
    i=len(prefix)-1
    width=breadth(prefix,i)
    low,high=mark(prefix,i),min(left(prefix,i))
    if step==1 and width==j and low<=2<=high:
        return True
    return any(breadth(source,h)==width and low<=mark(source,h)+step<=high
               for h in desc(source))

def admissible(letters,required,k,source,step,j):
    # Just one mutable order, no saved frames. Advance the rightmost changeable digit.
    prefix=()
    after=0
    while True:
        unused=tuple(x for x in letters if x not in prefix)
        if not unused:
            yield prefix
        else:
            small,large=min(unused),max(unused)
            for x in sorted(unused):
                if x<=after:
                    continue
                if small in required and x!=small:
                    continue
                if large not in required and x!=large:
                    continue
                trial=prefix+(x,)
                rest=tuple(y for y in unused if y!=x)
                if possible(trial,rest,required,k,source,step,j):
                    prefix,after=trial,0
                    break
            else:
                if not prefix:
                    return
                prefix,after=prefix[:-1],prefix[-1]
            continue
        if not prefix:
            return
        prefix,after=prefix[:-1],prefix[-1]

def children(w,key):
    if key==LEAF:
        p=w.index(1) if w else 0
        yield tuple(x+1 for x in (w[:p]+(0,)+w[p:]))
        return
    a,j=key
    assert j>=1 and 1<=a<=records(w)-j+1
    for v in admissible(tuple(x+1 for x in w)+(1,),{x+1 for x in tops(w)},records(w)-j+1,w,1,j):
        if legal(v) and extra(v)==key and consistent(w,v):
            yield v

def parents(v):
    if not v:
        return
    if len(v)==1 or 2 in tops(v):
        yield tuple(x-1 for x in v if x!=1),LEAF
        return
    key=extra(v)
    _,j=key
    for w in admissible(tuple(x-1 for x in v if x!=1),{x-1 for x in tops(v)},records(v)+j-1,v,-1,j):
        if legal(w) and consistent(w,v):
            yield w,key

def child(w,key):
    return next(children(w,key))

def parent(v):
    return next(parents(v),None)
