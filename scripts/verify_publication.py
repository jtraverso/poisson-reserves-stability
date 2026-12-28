"""Run from any directory with Python 3.12 and the pinned requirements."""
from pathlib import Path
from hashlib import sha256
import tempfile, re, json, shutil, subprocess, sys, zipfile
if not __debug__: raise SystemExit("Run without -O")
root=Path(__file__).resolve().parents[1]
p=root/'preprints/POISSON_RESERVES'
a,v,b,l,g=[p/t for t in ('01_manuscript','02_validation','03_reproducibility','05_formalization','06_proof_ledger')]
def read(f): return f.read_text(encoding='utf-8-sig')
def run(*args):
    return subprocess.check_output([sys.executable,'-B',*args],encoding='utf-8')
def check_manifest(data,fetch):
    names=[]
    for line in data.splitlines():
        h,k=line.split('  ',1)
        assert k not in names and sha256(fetch(k)).hexdigest()==h,k
        names.append(k)
    return names
if __name__=='__main__':
    if '--prepare' not in sys.argv:
        path=p/'04_integrity/manifest_sha256.txt'
        files=check_manifest(read(path),lambda k:(root/k).read_bytes())
        print('PASS SHA-256',len(files),'files')
    ledger=json.loads(read(l/'ledger.json'))
    log=read(l/'lean.log')
    rows=ledger['declarations']
    names={x['name'] for x in rows}
    assert len(names)==len(rows)==120 and sum(x['target'] for x in rows)==23
    assert 'Matched all 23 fully printed Lean types' in log and 'Checked axiom dependencies for 120 declarations' in log
    assert 'Build completed successfully' in log and str(ledger['run']) in log
    for x in rows:
        assert set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}
        msg='depends on axioms: ['+', '.join(x['axioms'])+']' if x['axioms'] else 'does not depend on any axioms'
        assert "'"+x['name']+"' "+msg in ' '.join(log.split()), x
    with zipfile.ZipFile(l/'lean-source.zip') as z:
        assert z.comment.decode()==ledger['commit']=='10d06090f97a1b0be074efcdfdd79296c249807c'
        assert z.read('SHA256SUMS')==(l/'proof-SHA256SUMS').read_bytes()
        fs=check_manifest(read(l/'proof-SHA256SUMS'),z.read)
        for file,name in [('GateAwareTransfer','markedPath_gate_aware_comparison'),('BankCharge','gateAwareCost_bound')]:
            assert 'theorem '+name+' ' in z.read('PoissonReserve/Paper1/'+file+'.lean').decode()
        print('PASS frozen source',len(fs),'hashes, 23 type targets and 120 logged axiom checks')
    en,es=[read(a/f'poisson_reserves_{x}.md') for x in ('en','es')]
    assert en.split('## References')[1].strip()==es.split('## Referencias')[1].strip()
    formulas=lambda s:re.findall(r'\$\$[\s\S]*?\$\$|\$[^$\n]+\$',re.sub(r'\\text\{[^}]*\}', '',s))
    assert formulas(en)==formulas(es)
    assert len(formulas(en)) == 1486
    print(run(b/'differences.py').strip())
    assert len(re.findall(r'^\[\d+\] ',en,re.M))==22
    doi = '10.5281/zenodo.25700866'
    assert '  doi: "'+doi+'"' in read(root/'CITATION.cff').split('preferred-citation:')[1]
    assert doi in read(root/'README.md')
    for src in [en,es]:
        recurrence = r'(d-2r-2n)\Delta^{n+1}\rho_r=2(r+2n)\Delta^n\rho_r+2n\Delta^{n-1}\rho_r'
        assert src.count(recurrence)==1
        weighted=src.split('### 7.3.')[1].split('## 8.')[0]
        assert r'\mu_i' not in weighted and weighted.count(r'\Lambda_F')==8
        assert src.count('\n$$\n')==174 and src.count(r'\tag{')==14
        assert src.splitlines()[4].endswith(f'[DOI {doi}](https://doi.org/{doi})')
        assert '0.000188499' not in src and src.count('0.000197756')==2
        assert src.count('<!-- end -->')==20
        assert all(s in src for s in ['0.091755','0.000099537','0.000197757','58/553','18351','gateAwareCost_bound','markedPath_gate_aware_comparison'])
        proof=src.split('### 4.3.')[1].split('### 4.7.')[0]
        assert '1938' not in proof and '2209' not in proof and '866' in proof and '2208' in proof
        ids=re.findall(chr(96)+'([^'+chr(96)+']+)'+chr(96),src.split(' 5.** ')[-1].split('\n## ')[0])
        assert len(ids)>35 and [s for s in ids if not any(n.endswith('.'+s) for n in names)]==['markedPath_gate_aware_comparison'],ids
    print('PASS bilingual concordance',len(formulas(en)),'formulas,',len(ids),'Table 5 names, 22 references')
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        for lang in ['en','es']:
            stem=a/('poisson_reserves_'+lang)
            run(b/'md2tex.py',stem.with_suffix('.md'),tmp/'paper.tex')
            assert read(tmp/'paper.tex')==read(stem.with_suffix('.tex'))
            tex=read(stem.with_suffix('.tex'))
            assert tex.count(recurrence)==1 and '<!--' not in tex
            assert tex.count(r'\begin{mainthm}')==1
            assert len(re.findall(r'\\begin\{(?:theorem|lemma|proposition|definition|remark|corollary)\}',tex))==19
            assert tex.count(r'\input{figures/fig')==3
            for f in [stem,l/('companion_'+lang),g/('proof_ledger_'+lang)]:
                assert f.with_suffix('.pdf').read_bytes().startswith(b'%PDF-')
                assert all(f.with_suffix(ext).is_file() for ext in ('.tex','.md'))
            md=read(g/('proof_ledger_'+lang+'.md'))
            tex=read(g/('proof_ledger_'+lang+'.tex'))
            for i,x in enumerate(rows,1):
                label=str(i)+(' T' if x['target'] else '')+' / '+str(len(x['axioms']))
                assert '| '+label+' | '+chr(96)+x['name']+chr(96)+' |' in md
                assert label+' & '+r'\path{'+x['name']+'}' in tex
        run(b/'gen_overload_data.py',tmp/'figure.dat')
        assert read(tmp/'figure.dat')==read(a/'figures/overload.dat')
        folder='two_block_certificate'
        shutil.copytree(b/folder,tmp/folder,ignore=shutil.ignore_patterns('*.json'))
        out=run(tmp/folder/'two_block_optimal_profile_certificate.py')
        ref='two-block-optimal-profile-certificate.json'
        assert json.loads(read(tmp/folder/ref))==json.loads(read(b/folder/ref))
        print('PASS Markdown to TeX, 18 editions and formats, Figure 3, two-block certificate')
        for name in ['table4','poisson_min','load16','mix']:
            out=run(b/(name+'.py'))
            if '--prepare' in sys.argv:
                (v/(name+'.log')).write_text(out,encoding='utf8',newline='\n')
            assert out.strip()==read(v/(name+'.log')).strip()
            print('PASS',name)
    with zipfile.ZipFile(b/'reference/atlas-universal-091755-certificados.zip') as z:
        atlas=json.loads(z.read('atlas-091755-receipt.json'))
        assert atlas['status']=='PASS' and atlas['target']=='18351/200000'
        assert len(json.loads(z.read('atlas-091755-manifest.json'))['records'])==1938
        assert atlas['geometry']['gaps']==0 and atlas['geometry']['covered']==3544
        assert sum(atlas['counts'].values())==2027127 and atlas['exact_cells']==1254
    with zipfile.ZipFile(b/'reference/puente-finito-091751-certificados.zip') as z:
        receipts=[json.loads(s) for s in z.read('finite-bridge-certo-receipt.jsonl').splitlines() if s.strip()]
        bridge=next(r for r in receipts if r['target']=='1147/12500')
        assert bridge['status']=='PASS' and bridge['counts']['ray_signs']==2209
        assert bridge['counts']['residual_cases']==80 and bridge['counts']['rescue_interval_signs']==23
    with zipfile.ZipFile(b/'reference/reserva-dos-bancos-certificados.zip') as z:
        records=json.loads(z.read('two-bank-reserve-receipt.json'))
        assert records[0]['s']==1 and records[0]['status']=='PASS_RANK_ONE'
    print('PASS historical receipts, separate from the frozen proof')
    for f in root.rglob('*.md'):
        content=re.sub(r'\$\$[\s\S]*?\$\$|\$[^$\n]+\$', '',read(f))
        for link in re.findall(r'\[[^\]\n]*\]\(([^)]+)\)',content):
            if not link.startswith(('https:','http:','#','mailto:')):
                assert (f.parent/link.split('#')[0]).exists(),(f.name,link)
    print('PASS local Markdown links. Recorded Lean evidence only. No release action.')
