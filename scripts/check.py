from pathlib import Path
import re,sys
allow={'propext','Classical.choice','Quot.sound'}
def check(src,out):
 names=re.findall(r'^#print axioms (\S+)$',src,re.M)
 if not names or len(names)!=len(set(names)):raise ValueError('duplicate or absent audit')
 found=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",out,re.M)
 if [n for n,_ in found]!=names:raise ValueError('missing, repeated or out of order')
 for n,raw in found:
  if not re.search('^'+re.escape(n)+r'(?:\s|\.|:)',out,re.M):raise ValueError('missing type '+n)
  axioms=[re.sub(r'\.\{[A-Za-z0-9_ ]+\}$','',a.strip()) for a in raw.split(',')] if raw else []
  if not set(axioms)<=allow:raise ValueError((n,axioms))
 if 'sorryAx' in out or 'error:' in out:raise ValueError('error')
 return len(found)
def tests():
 src='#print axioms P32.example'
 prefix='P32.example : True\n'
 x=prefix+"'P32.example' depends on axioms: [propext,\n Classical.choice.{u}, Quot.sound.{u}]"
 assert check(src,x)==1
 for a in [x.replace('Quot.sound.{u}','sorryAx'),x[:-1],prefix,x[len(prefix):],x+'\n'+x]:
  try:check(src,a)
  except ValueError:continue
  raise ValueError('mutation escaped')
if __name__=='__main__':
 tests()
 n=check(Path('Audit.lean').read_text(),Path(sys.argv[1]).read_text())
 print(f'{n} type and transitive axiom reports pass; multiline positive and 5 negative controls pass')
