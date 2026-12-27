"""Fault injection and static dependency audit. Never imported from direct.py."""
import ast,os,sys,hashlib
from pathlib import Path
sys.path.insert(0,os.path.dirname(os.path.realpath(__file__)))
import direct as d
import reference as r

def statics():
    src=Path(d.__file__).read_bytes()
    a=ast.parse(src)
    print('direct',hashlib.sha256(src).hexdigest())
    imports=[ast.unparse(t) for t in ast.walk(a) if isinstance(t,(ast.Import,ast.ImportFrom))]
    print('imports',imports)
    assert imports==['from itertools import permutations']
    funcs={n.name:n for n in a.body if isinstance(n,ast.FunctionDef)}
    def edges(t):
        return {n.func.id for n in ast.walk(t) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name)}
    calls={k:edges(v) for k,v in funcs.items()}
    for key,vals in calls.items():
        print(key,*sorted(vals))
        assert not (vals-set(funcs)-{'permutations','sum','min','max','len','int','tuple','zip','range','enumerate','next','any'})
    def walk(k,ancestors):
        assert k not in ancestors
        for q in calls[k]&set(calls):
            walk(q,ancestors|{k})
    for k in funcs: walk(k,set())
    print('acyclic, no oracle, no file/cache API')

def fault(mistake):
    def revised(w,i):
        result=0
        for h in range(i+1,len(w)):
            z=min(w[i:h+1])
            if w[h]==z:continue
            b=d.mark(w,i,z+1)
            if mistake=='global': b=d.mark(w,i)
            elif mistake=='position': b=min(d.left(w,i))
            if w[h]>w[h-1]: result+=int(w[h]>b)
            elif d.mark(w,h,z+(mistake=='omit_boundary'))>b:
                result+=1-d.breadth(w,h)
        return result
    for n in range(3,8):
        for w in r.permutations(range(1,n+1)):
            if not r.avoids(w):continue
            for i in d.desc(w):
                good=sum(d.contribution(w,i,h) for h in range(i+1,n))
                bad=revised(w,i)
                if good!=bad:
                    f=r.psi(w)
                    for _ in range(d.mark(w,i)-2): f=r.undo(f)[0]
                    true=r.undo(f)[1]
                    assert true==(good+1,d.breadth(w,i))
                    print('REJECT',mistake,w,'position',i+1,'correct a−1',good,'fault',bad,'reference',true)
                    return
    raise AssertionError(mistake)

def sample_fault():
    w=(1,2,3)
    good={k:d.child(w,k) for k in r.keys(3)}
    assert all(r.readback(v)==(w,k) and d.parent(v)==(w,k) for k,v in good.items())
    x,y=(1,1),(2,1)
    wrong=good.copy()
    wrong[x],wrong[y]=wrong[y],wrong[x]
    badrev={v:(w,k) for k,v in wrong.items()}
    assert all(badrev[v]==(w,k) and d.records(v)==d.records(good[k]) for k,v in wrong.items())
    reject=[k for k,v in wrong.items() if r.grow(r.psi(w),k)!=r.psi(v)]
    ir=[v for v,key in badrev.items() if r.readback(v)!=key]
    assert set(reject)=={x,y} and set(ir)=={good[x],good[y]}
    print('REJECT sync',reject,ir)
    r.sample()
if __name__=='__main__':
    statics()
    sample_fault()
    for k in ('global','position','omit_boundary'):fault(k)
