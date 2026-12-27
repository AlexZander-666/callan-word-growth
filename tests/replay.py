"""Single-thread full comparison including all solutions, not merely the first hit."""
from pathlib import Path
import sys,time,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
import direct as plain
import select_word as filtered
import reference as ref

def allcases(n):
    for size in range(n+1):
        for w in ref.permutations(range(1,size+1)):
            if not ref.avoids(w): continue
            f=ref.psi(w)
            for key in ref.keys(len(f)):
                v=ref.lam(ref.grow(f,key))
                assert ref.readback(v)==(w,key)
                yield w,key,v

def verify(engine,cases):
    t=time.monotonic()
    u=time.process_time()
    s=hashlib.sha256()
    total=0
    got=set()
    assert engine.parent(()) is None
    for w,key,v in cases:
        vs=list(engine.children(w,key))
        ps=list(engine.parents(v))
        assert vs==[v] and ps==[(w,key)],(engine.__name__,w,key,v,vs,ps)
        assert v not in got
        got.add(v)
        s.update((str((vs,ps))+'\n').encode())
        total+=1
    print(engine.__name__,total,'edges checked each way',s.hexdigest(),
          'wall',round(time.monotonic()-t,4),'CPU',round(time.process_time()-u,4),flush=True)
    return got

if __name__=='__main__':
    n=int(sys.argv[1])
    cases=list(allcases(n))
    expected={v for i in range(1,n+2) for v in ref.permutations(range(1,i+1)) if ref.avoids(v)}
    assert len(expected)==len(cases)
    for engine in ([plain,filtered] if len(sys.argv)==2 else [filtered]):
        assert verify(engine,cases)==expected
    print('all nonempty outputs through',n+1,'covered exactly once')
