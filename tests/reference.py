"""Isolated definition oracle. Forest of (rank, children), virtual root 0 omitted."""
from itertools import permutations
from collections import Counter

LEAF='leaf'

def ranks(f,fn):
    return tuple((fn(x),ranks(c,fn)) for x,c in f)

def labels(f):
    return [v for x,c in f for v in ([x]+labels(c))]

def leaves(f):
    return [v for x,c in f for v in (leaves(c) if c else [x])]

def std(w):
    s=sorted(w)
    return tuple(s.index(x)+1 for x in w)

def normalize(f):
    s=sorted(labels(f))
    return ranks(f,lambda x:s.index(x)+1)

def inc(f): return ranks(f,lambda x:x+1)
def dec(f): return ranks(f,lambda x:x-1)
def E(f): return ((1,()),)+inc(f)
def grow(f,key):
    if key==LEAF: return E(f)
    a,j=key
    assert 1<=a<=len(f)-j+1 and j>=1
    i=a-1
    g=inc(f)
    return g[:i]+((1,g[i:i+j]),)+g[i+j:]

def undo(f):
    i=next(i for i,(x,_) in enumerate(f) if x==1)
    c=f[i][1]
    if not c: assert i==0
    return dec(f[:i]+c+f[i+1:]), ((i+1,len(c)) if c else LEAF)

def theta(f):
    if not f: return ()
    n=len(labels(f))
    if f[-1][0]==n: return E(f[:-1])
    q,key=undo(f)
    if key!=LEAF: return grow(theta(q),key)
    r=((2,()),)+ranks(theta(q),lambda x:x+(x!=1))
    i=next(i for i,(x,_) in enumerate(r) if x==1)
    c=r[i][1]
    assert i>0 and c
    return r[:i-1]+((1,(r[i-1],)+c[:-1]),c[-1])+r[i+1:]

def phi(f):
    if not f: return ()
    n=len(labels(f))
    m=leaves(f)[0]
    if m==1: return dec(f[1:])+((n,()),)
    i=next(i for i,(x,_) in enumerate(f) if x==1)
    if m==2 and i+1<len(f):
        c=f[i][1]
        t=f[:i]+(c[0],(1,c[1:]+(f[i+1],)))+f[i+2:]
        assert t[0]==(2,())
        return E(phi(ranks(t[1:],lambda x:x-(x!=1))))
    q,key=undo(f)
    return grow(phi(q),key)

def psi(w,correct=True):
    if not w: return ()
    i=w.index(1)
    l,r=w[:i],w[i+1:]
    a=psi(std(r),correct)
    if correct and len(w)>3: a=theta(a)
    t=tuple(x-1 for x in sorted(r))
    b=((0,psi(std(l),correct)),)
    s=tuple(x-1 for x in sorted(l))+(len(w),)
    return ranks(a,lambda x:t[x-1])+ranks(b,lambda x:s[x])

def lam(f):
    if not f: return ()
    n=len(labels(f))
    l=lam(normalize(f[-1][1]))
    r=lam(phi(normalize(f[:-1])))
    vl=sorted(labels(f[-1:]))
    assert vl.pop()==n
    vr=sorted(labels(f[:-1]))
    return tuple(vl[x-1]+1 for x in l)+(1,)+tuple(vr[x-1]+1 for x in r)

def avoids(w):
    return not any(w[j]<w[i]<w[i+1]<w[h] for i in range(len(w)-3)
        for j in range(i+2,len(w)-1) for h in range(j+1,len(w)))

def keys(k):
    return [LEAF]+[(a,j) for j in range(1,k+1) for a in range(1,k-j+2)]

def kstat(w):
    return sum(x==min(w[i:]) for i,x in enumerate(w))

def readback(w):
    s,key=undo(psi(w))
    return lam(s),key

def sample():
    printed={'123':'1234 1423 1324 2134 1342 2413 2341','213':'3124 3142 3214 3241'}
    for parent,children in printed.items():
        w=tuple(map(int,parent))
        f=psi(w)
        tab={key:lam(grow(f,key)) for key in keys(len(f))}
        assert set(tab.values())=={tuple(map(int,c)) for c in children.split()}
        assert Counter(map(kstat,tab.values()))==Counter({i:i for i in range(1,len(f)+1)}|{len(f)+1:1})
        for key,v in tab.items():
            assert readback(v)==(w,key) and avoids(v) and psi(v)==grow(f,key)
            print(parent,key,''.join(map(str,v)),kstat(v),readback(v))
        if parent=='123':
            app={tuple(x+(x>=t) for x in w)+(t,) for t in range(1,5)}
            assert len(app)==4 and all(avoids(v) for v in app) and set(tab.values())!=app
            print('append',sorted(app),'missing',len(set(tab.values())-app),'extraneous',len(app-set(tab.values())))
            wrong=dict(tab)
            x,y=(1,1),(2,1)
            wrong[x],wrong[y]=wrong[y],wrong[x]
            inv={v:k for k,v in wrong.items()}
            assert set(wrong.values())==set(tab.values()) and all(inv[v]==k and kstat(v)==kstat(tab[k]) for k,v in wrong.items())
            bad=[k for k,v in wrong.items() if psi(v)!=grow(f,k)]
            wrong_inverses=[v for v,k in inv.items() if readback(v)!=(w,k)]
            assert set(bad)=={x,y} and len(wrong_inverses)==2
            print('synchronized fault',bad,wrong_inverses,'set, labels, roundtrip PASS; exact keys REJECT')
    w1,w2=(1,2,4,3),(1,4,2,3)
    assert psi(w1)==psi(w2,False) and psi(w2)==psi(w1,False) and psi(w1)!=psi(w2)
    for w in (w1,w2):
        q,key=undo(psi(w,False))
        print('theta fault',w,'Psi',readback(w),'Gamma',(lam(q),key))
        assert readback(w)!=(lam(q),key)
    assert psi(())==() and lam(())==() and lam(grow((),LEAF))==(1,) and readback((1,))==((),LEAF)
    print('boundary and faults OK')

if __name__=='__main__': sample()
