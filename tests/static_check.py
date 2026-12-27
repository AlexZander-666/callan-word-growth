"""Independent static-cut validation. Only this check imports the tree oracle."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import direct as d
import reference as r

def visits(f):
    for x,c in f:
        yield x,c
        yield from visits(c)
def canonical(f):
    nodes=list(visits(f))
    assert sorted(x for x,c in nodes)==list(range(1,len(nodes)+1))
    assert all(x<y for x,c in nodes for y,_ in c) and r.leaves(f)==sorted(r.leaves(f))
def section(f,threshold):
    # Maximal connected pieces induced by the labels >= threshold, in plane order.
    for x,c in f:
        if x>=threshold:
            yield x
        else:
            yield from section(c,threshold)
def static(f,alphabet):
    info=[]
    for x,c in sorted(visits(f)):
        if c:
            info.append((alphabet[x-1],len(c),list(section(f,x)).index(x)))
    return info
def check(w):
    f=r.psi(w)
    g=r.theta(f)
    canonical(f)
    canonical(g)
    assert r.phi(g)==f and r.theta(r.phi(f))==f
    assert r.lam(f)==w
    assert d.records(w)==len(f)==len(g)
    assert set(r.leaves(f))=={x-1 for x in d.tops(w)}|({len(w)} if w else set())
    assert set(r.leaves(g))==d.tops(w)|set(w[:1])
    old=static(f,range(2,len(w)+2))
    new=static(g,range(1,len(w)+1))
    assert [z[1:] for z in old]==[z[1:] for z in new]
    predicted=sorted((d.mark(w,i),d.breadth(w,i),sum(d.contribution(w,i,h)
                 for h in range(i+1,len(w)))) for i in d.desc(w))
    assert predicted==old,(w,old,predicted)
    return len(old)
def batch(n):
    results=[check(w) for w in r.permutations(range(1,n+1)) if r.avoids(w)]
    print('n',n,'legal',len(results),'comparisons',sum(results),flush=True)
if __name__=='__main__':
    w=(2,6,3,5,1,4)
    print('263514',check(w),'positions',r.leaves(r.psi(w)),'omitted correction',r.leaves(r.psi(w,False)))
    assert r.leaves(r.psi(w,False))!=sorted(r.leaves(r.psi(w,False)))
    for n in range(int(sys.argv[1])+1): batch(n)
