"""This file, unlike direct.py, may use the independent definitions for testing."""
import sys,os
sys.path.insert(0,os.path.dirname(os.path.realpath(__file__)))
import direct as d
import reference as r

def one(w):
    f=r.psi(w)
    assert r.lam(f)==w and r.phi(r.theta(f))==f and r.theta(r.phi(f))==f
    assert set(w)==({1} if w else set())|d.tops(w)|{d.mark(w,i) for i in d.desc(w)}
    for i in d.desc(w):
        b=d.mark(w,i)
        x=1+sum(d.contribution(w,i,h) for h in range(i+1,len(w)))
        j=d.breadth(w,i)
        # Validation of static word identities only, never used by the word procedure.
        g=f
        for _ in range(b-2):
            g=r.undo(g)[0]
        key=r.undo(g)[1]
        assert (x,j)==key,(w,i,b,x,j,key)
    if w and 2 not in d.tops(w) and len(w)>1:
        assert d.extra(w)==r.readback(w)[1]

def compare(n):
    count=0
    for w in r.permutations(range(1,n+1)):
        assert d.legal(w)==r.avoids(w)
        if not d.legal(w): continue
        one(w)
        count+=1
    print('word identity check',n,count,flush=True)

def goal(w):
    for key in r.keys(r.kstat(w)):
        v=r.lam(r.grow(r.psi(w),key))
        assert list(d.children(w,key))==[v],(w,key,v,list(d.children(w,key)))
        assert list(d.parents(v))==[(w,key)] and r.readback(v)==(w,key)
        print(w,key,v,d.parent(v))
    assert d.parent(()) is None
if __name__=='__main__':
    goal(())
    goal((1,2,3))
    goal((2,1,3))
    for n in range(1,1+int(sys.argv[1])): compare(n)
