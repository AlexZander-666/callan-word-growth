"""Word-only comparison and selection. Positions are zero-based; a,j are one-based."""
from itertools import permutations

LEAF = 'leaf'

def records(w):
    return sum(x == min(w[i:]) for i,x in enumerate(w))

def tops(w):
    return {y for x,y in zip(w,w[1:]) if x < y}

def legal(w):
    return not any(x < y and any(z < x and any(t > y for t in w[h+1:])
                   for h,z in enumerate(w[i+2:],i+2)) for i,(x,y) in enumerate(zip(w,w[1:])))

def desc(w):
    return (i for i in range(1,len(w)) if w[i-1] > w[i])

def left(w,i):
    r=i
    while r and w[r-1]>w[i]:
        r-=1
    return w[r:i]

def breadth(w,i):
    return records(left(w,i))

def mark(w,i,lower=0):
    b=min(left(w,i))
    lo=w[i]
    for p in range(i-1,-1,-1):
        if w[p]>=lo:
            continue
        lo=w[p]
        if lo<lower:
            break
        if b>w[p+1]:
            continue
        e=p+1
        while e<len(w) and w[e]>lo:
            e+=1
        b=max(w[v] for v in range(p+1,e) if w[v]<b and (v==p+1 or w[v]<w[v-1]))
    return b

def contribution(w,i,h):
    m=min(w[i:h+1])
    if w[h]==m:
        return 0
    threshold=mark(w,i,m+1)
    if w[h]>w[h-1]:
        return int(w[h]>threshold)
    return 1-breadth(w,h) if mark(w,h,m)>threshold else 0

def extra(w):
    i=next(i for i in desc(w) if mark(w,i)==2)
    return (1+sum(contribution(w,i,h) for h in range(i+1,len(w))),breadth(w,i))

def consistent(old,new):
    for i in desc(old):
        x=mark(old,i)+1
        s=next((s for s in desc(new) if mark(new,s)==x),None)
        if s is None or breadth(old,i)!=breadth(new,s):
            return False
        delta=0
        for offset in range(1,max(len(old)-i,len(new)-s)):
            if i+offset<len(old):
                delta+=contribution(old,i,i+offset)
            if s+offset<len(new):
                delta-=contribution(new,s,s+offset)
        if delta:
            return False
    return True

def orders(letters,required):
    for w in permutations(letters):
        if tops(w)==required and legal(w):
            yield w

def children(w,key):
    if key==LEAF:
        p=w.index(1) if w else 0
        yield tuple(x+1 for x in (w[:p]+(0,)+w[p:]))
        return
    a,j=key
    assert 1<=a<=records(w)-j+1 and j>=1
    for v in orders(tuple(x+1 for x in w)+(1,),{x+1 for x in tops(w)}):
        if records(v)==records(w)-j+1 and extra(v)==key and consistent(w,v):
            yield v

def parents(v):
    if not v:
        return
    if len(v)==1 or 2 in tops(v):
        yield tuple(x-1 for x in v if x!=1),LEAF
        return
    key=extra(v)
    a,j=key
    for w in orders(tuple(x-1 for x in v if x!=1),{x-1 for x in tops(v)}):
        if records(w)==records(v)+j-1 and consistent(w,v):
            yield w,key

def child(w,key):
    return next(children(w,key))

def parent(v):
    return next(parents(v),None)
