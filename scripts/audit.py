"""Generate an explicit audit of all exported project declarations."""
import re
from pathlib import Path
def declarations(folder):
 for f in sorted(folder.glob("*.lean")):
  if f.stem=="Audit":continue
  ns=[]
  for line in f.read_text().splitlines():
   s=line.split()
   if not s:continue
   if s[0]=="namespace":ns.append(s[1])
   if s[0]=="end" and ns:ns.pop()
   if s[0] in ('theorem','def','abbrev','lemma','inductive','structure'):
    name=".".join(ns+[s[1]])
    assert re.fullmatch(r"P32\.[\w'.]+",name),(f,name)
    yield name
  assert not ns,f
if __name__=='__main__':
 names=list(declarations(Path.cwd()))
 assert len(set(names))==len(names)
 with Path(__import__('sys').argv[1]).open('x') as o:
  print('import P32\nset_option pp.universes true\nset_option pp.fullNames true',file=o)
  for n in names:print('#check '+n+'\n#print axioms '+n,file=o)
 print(len(names))
