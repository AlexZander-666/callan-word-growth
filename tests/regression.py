"""Paired source inputs fixed before testing prefix pruning."""
import sys,math,hashlib,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import reference as r
import direct as plain
import select_word as early
from replay import verify,allcases

def count(cases):
    full=candidate=filt=0
    for w,key,v in cases:
        if key==plain.LEAF: continue
        _,j=key
        for src,dst,step in ((w,v,1),(v,w,-1)):
            full+=math.factorial(len(dst))
            letters=tuple(x+step for x in src if step==1 or x>1)+((1,) if step==1 else ())
            needed={x+step for x in plain.tops(src)}
            k=len([i for i in range(len(dst)) if min(dst[i:])==dst[i]])
            candidate+=sum(1 for t in plain.orders(letters,needed) if plain.records(t)==k)
            filt+=sum(1 for t in early.admissible(letters,needed,k,src,step,j))
    print('all orders',full,'unpruned pass avoidance/tops/k',candidate,'prefix-complete',filt)
    assert filt<=candidate<=full

streams=[tuple(range(1,7)),tuple(range(6,0,-1)),(2,6,3,5,1,4)]
cases=[(w,k,r.lam(r.grow(r.psi(w),k))) for w in streams for k in r.keys(r.kstat(w))]
assert verify(plain,cases)==verify(early,cases)
count(cases)
count(list(allcases(5)))
