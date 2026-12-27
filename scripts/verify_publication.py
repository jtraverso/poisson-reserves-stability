"""Check the staging tree, or validate the complete private review distribution."""
import argparse,hashlib,json,re,subprocess,sys,tempfile
from pathlib import Path
if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
parser=argparse.ArgumentParser()
parser.add_argument('--structure',action='store_true',help='only inspect the prepublication layout')
args=parser.parse_args()
root=Path(__file__).resolve().parents[1]
pub=root/'publication'
series=root/'preprints/POISSON-RESERVES'
package=pub/'review-draft-4'
def read(p):return p.read_text(encoding='utf-8-sig')
def load(p):return json.loads(read(p))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def manifest(base,file):
    entries={}
    for line in read(file).splitlines():
        key,name=line.split('  ',1)
        assert name not in entries and re.fullmatch('[0-9a-f]{64}',key),name
        p=(base/name).resolve()
        assert p.is_relative_to(base.resolve()) and p.is_file() and (sha(p)==key or (file.name=='SHA256SUMS' and hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()==key)),name
        entries[name]=key
    assert entries
    return set(entries)
proof=load(pub/'receipts/review-draft-4/proof.json')
assert proof['approval'] is False and proof['stage']=='review'
assert proof['commit']=='10d06090f97a1b0be074efcdfdd79296c249807c'
assert proof['run']==52134293688 and proof['distinct']==120 and proof['comparison_types']==23
for name in ['AUDIT','PROVENANCE','RELEASE_GATE','RELEASE_NOTES','README']:
    assert (pub/(name+'.md')).is_file()
for name in ['01_manuscript','02_validation','03_reproducibility','05_formalization']:
    assert (series/name/'README.md').is_file()
assert 'version: "review-draft-4"' in read(root/'CITATION.cff')
assert 'EDITORIAL_DRAFT_WITH_OPEN_GATES' in read(pub/'RELEASE_GATE.md')
if (root/'PoissonReserveSolution.lean').exists():
    assert hashlib.sha256((root/'SHA256SUMS').read_bytes().replace(b'\r\n',b'\n')).hexdigest()==proof['proof_manifest_sha256']
    names=manifest(root,root/'SHA256SUMS')
    assert 'PoissonReserveSolution/WeightedPair.lean' in names
    assert 'public import PoissonReserveSolution.WeightedPair' in read(root/'PoissonReserveSolution.lean')
print('PASS publication structure and proof record. Release remains on hold.')
if args.structure:sys.exit(0)
if not package.exists():sys.exit('Full audit requires the private review package.')
entries=manifest(root,root/'REVIEW-SHA256SUMS')
assert entries=={x.relative_to(root).as_posix() for x in root.rglob('*') if x.is_file() and x.name!='REVIEW-SHA256SUMS' and '.git' not in x.parts and '__pycache__' not in x.parts}
m=package/'01_manuscript'
s=package/'03_reproducibility'
v=package/'02_validation'
l=package/'05_formalization'
md=m/'poisson-reserves-en.md'
tex=md.with_suffix('.tex')
pdf=md.with_suffix('.pdf')
for path in series.rglob('*'):
    if path.is_file() and path.name!='README.md':
        assert sha(path)==sha(package/path.relative_to(series)),path
for path in root.rglob('*.md'):
    prose=re.sub(r'(?ms)^\$\$[ \t]*\n.*?^\$\$[ \t]*$|\$[^$\n]*\$', '', read(path))
    for rel in re.findall(r'\]\(([^)\s]+)\)',prose):
        if rel.startswith(('https:','http:','mailto:','#')):continue
        item=(path.parent/rel.split('#')[0]).resolve()
        assert item.is_relative_to(root) and item.exists(),(path,rel)
report=load(v/'render.json')
assert report['pdf']==sha(pdf) and report['pages']==len(report['png_sha256'])
assert 'Review draft 4' in read(md) and 'Review draft 4' in read(tex)
assert all(x in read(md) for x in ['Proposition 7.4','0.000099537','0.000109462','8467462375634925211258866055'])
audit=load(l/'ledger.json')
assert audit['commit']==proof['commit'] and audit['run']==proof['run']
records=audit['declarations']
names={n['name'] for n in records}
assert len(records)==len(names)==120
assert [sum(n[k] for n in records) for k in ['target','research']]==[23,106]
assert sum(n['target'] and n['research'] for n in records)==18
assert {'PoissonReserve.Paper1.weighted_example_pair','PoissonReserve.Paper1.weighted_example_r3'}<=names
assert 'Matched all 23 fully printed Lean types' in read(l/'lean.log')
for n in records:
    assert set(n['axioms'])<={'propext','Classical.choice','Quot.sound'}
    assert "'"+n['name']+"'" in read(l/'lean.log')
assert sha(l/'proof-SHA256SUMS')==proof['proof_manifest_sha256']
assert sha(l/'WeightedPair.lean')+'  PoissonReserveSolution/WeightedPair.lean' in read(l/'proof-SHA256SUMS')
def run(script,*args):
    return subprocess.check_output([sys.executable,'-B',s/script,*args],text=True)
with tempfile.TemporaryDirectory() as td:
    tmp=Path(td)
    run('md2tex.py',md,tmp/tex.name)
    assert read(tmp/tex.name)==read(tex)
    run('gen_overload_data.py',tmp/'data')
    assert sha(tmp/'data')==sha(m/'figures/overload.dat')
for script in ['load16','mix']:
    text=run(script+'.py')
    assert 'PASS' in text and '244' in text and 'negative control rejected' in text
    assert text.strip()==read(v/(script+'.log')).strip()
assert json.loads(run('two_block_certificate/two_block_optimal_profile_certificate.py'))['status']=='PASS_EXACT_RATIONAL'
print('PASS review package, links, 120 declarations, TeX, figure data, both weighted tests and two-block check.')
