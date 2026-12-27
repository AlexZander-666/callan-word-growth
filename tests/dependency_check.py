"""Check the two word programs' dependencies and their public edge behavior."""
import ast
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import direct
import select_word
SAFE={'sum','min','max','sorted','len','int','tuple','zip','range','enumerate','next','any'}
def audit(path,code=None):
    tree=ast.parse(path.read_bytes() if code is None else code)
    functions={f.name:f for f in tree.body if isinstance(f,ast.FunctionDef)}
    allowed={}
    for node in ast.walk(tree):
        if isinstance(node,ast.Attribute):
            assert ast.unparse(node)=='w.index'
        if isinstance(node,ast.ImportFrom):
            assert node.module in ('itertools','direct')
            for name in node.names:
                assert name.asname is None
                allowed[name.name]=node.module
        assert not isinstance(node,(ast.Import,ast.Global,ast.Nonlocal,ast.With,ast.AsyncWith))
    if path.name=='direct.py':
        assert allowed=={'permutations':'itertools'}
    else:
        assert all(v=='direct' for v in allowed.values())
    edges={}
    for k,f in functions.items():
        calls=[]
        for x in ast.walk(f):
            if not isinstance(x,ast.Call): continue
            if isinstance(x.func,ast.Attribute):
                assert ast.unparse(x)=='w.index(1)'
            else: calls.append(x.func)
        assert all(isinstance(x,ast.Name) for x in calls)
        deps={x.id for x in calls}
        assert deps<=set(functions)|SAFE|set(allowed)
        edges[k]=deps&set(functions)
    def visit(k,path):
        assert k not in path
        for q in edges[k]:
            visit(q,path+[k])
    for k in functions:
        visit(k,[])
    print(path.name,'acyclic functions',len(functions),'imports',sorted(allowed))
for mod in (direct,select_word):
    path=Path(mod.__file__)
    audit(path)
    for mutant in (path.read_text().replace('w.index(1)','w.index(2)'), 'import reference\n'+path.read_text()):
        try: audit(path,mutant)
        except AssertionError: pass
        else: raise AssertionError('invalid dependency undetected')
    print('wrong index and forbidden import rejected')
    assert list(mod.parents(()))==[]
    assert mod.parent(()) is None
    assert mod.parent((1,))==((),mod.LEAF)
    assert mod.child((),mod.LEAF)==(1,)
    print(mod.__name__,'empty and singleton OK')
