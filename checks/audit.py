from pathlib import Path
import json,re,subprocess,tempfile
cfg=json.loads(Path('comparator.json').read_text())
names=cfg['theorem_names']
assert len(names)==len(set(names))==23
extra=Path('checks/Additional.txt')
more=extra.read_text().splitlines()
assert len(names+more)==len(set(names+more))==120
assert set(cfg['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'}
def lean(imports,body):
 with tempfile.TemporaryDirectory() as tmp:
  src=Path(tmp)/'Check.lean'
  src.write_text(''.join('import '+m+'\n' for m in imports)+body+'\n')
  proc=subprocess.run(['lake','env','lean',str(src)],text=True,stdout=subprocess.PIPE)
  if proc.returncode:
   print(proc.stdout,flush=True)
   proc.check_returncode()
  return proc.stdout
solution=cfg['solution_module']
output=lean([solution],'\n'.join('#print axioms '+n for n in names+more))
print(output,flush=True)
for name in names+more:
 if "'"+name+"' does not depend on any axioms" in output:continue
 m=re.search("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",output)
 assert m and set(re.findall(r'[\w.]+',m[1]))<=set(cfg['permitted_axioms']),name
print('Checked axiom dependencies for',len(names+more),'declarations',flush=True)
body='set_option pp.all true\nset_option format.width 1000000\n'+'\n'.join('#check @'+n for n in names)
def read(mod):return [s for s in lean([mod],body).splitlines() if any(n in s for n in names)]
a,b=map(read,[cfg['challenge_module'],solution])
assert len(a)==len(b)==len(names),(len(a),len(b))
if a!=b:
 for i,(x,y) in enumerate(zip(a,b)):
  if x!=y:
   j=next((k for k,(c,d) in enumerate(zip(x,y)) if c!=d),min(len(x),len(y)))
   print(names[i],j,x[max(j-40,0):j+160],y[max(j-40,0):j+160])
 raise SystemExit('Review signature differences')
print('Matched all 23 fully printed Lean types')
