"""md2tex.py IN.md OUT.tex -- generate the LaTeX manuscript from the Markdown source of truth.

The layout comes from the series template (01_manuscript/series_en.tex, preamble below).
Numbering is written in the Markdown; this script checks that LaTeX's automatic counters
reproduce it (sections, shared theorem counter per section, tables, figures) and keeps the
equation numbers as \\tag{n}.  Conventions of the Markdown source:
  * a theorem-like statement starts with '**Theorem 3.1** (title).' and ends at the first blank line;
  * a proof starts with '*Proof...*' and ends at the line containing the end-of-proof sign;
  * '> **Figure n.** caption' is followed by notes or a data table that are skipped and
    replaced by \\input{figures/fig<n>.tex};
  * '**Table n.** caption' precedes a pipe table.
"""
import re, sys

src, out = sys.argv[1], sys.argv[2]
L = open(src, encoding='utf-8').read().split('\n')

PREAMBLE = r"""% GENERATED from the corresponding Markdown file by 03_reproducibility/md2tex.py. Do not edit by hand.
% Compile twice with XeLaTeX in this directory.
\input{series_en}
\usepackage{amsthm}
\usepackage{alltt}
\usepackage[compatibility=false]{caption}
\captionsetup{font=normalsize,labelfont=normalfont}
\usepackage{tikz}
\usetikzlibrary{arrows.meta,positioning,calc}
\usepackage{pgfplots}
\pgfplotsset{compat=1.18}
\setcounter{secnumdepth}{2}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem*{mainthm}{Main Theorem}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
\newcommand{\id}[1]{\path{#1}}
\newcommand{\E}{\mathbb E}
\newcommand{\Prob}{\mathbb P}
\newcommand{\gbar}{\bar g}
"""


companion = src.endswith('companion_en.md')
if companion:
    PREAMBLE = PREAMBLE.replace(r'\input{series_en}',r'\input{../01_manuscript/series_en}')
es = src.endswith('_es.md')
if es:
    names = {'Theorem':'Teorema','Lemma':'Lema','Proposition':'Proposición','Corollary':'Corolario','Definition':'Definición','Remark':'Observación','Main Theorem':'Teorema principal','Table':'Tabla','Figure':'Figura'}
    # Match "Teorema principal" before the shorter prefix "Teorema".
    for en, loc in sorted(names.items(), key=lambda pair: -len(pair[1])):
        PREAMBLE = PREAMBLE.replace('{'+en+'}', '{'+loc+'}')
        L = [re.sub(r'^((?:> )?\*\*)'+loc+r'\b',lambda m:m[1]+en,line) for line in L]
    L=[line.replace('## Referencias','## References').replace('## Apéndice ','## Appendix ').replace('*Demostración del teorema ','*Proof of teorema ').replace('*Demostración de ','*Proof of ').replace('*Demostración.','*Proof.').replace('*Demostración (esquema).','*Proof sketch.') for line in L]
    PREAMBLE += r"""
\AtBeginDocument{\renewcommand{\proofname}{Demostración}\renewcommand{\tablename}{Tabla}\renewcommand{\figurename}{Figura}\renewcommand{\refname}{Referencias}}
"""

def capt(t):
    t = inline(t)
    return re.sub(r'\\id\{([^}]*)\}', lambda m: '\\texttt{' + m.group(1).replace('_', '\\_') + '}', t)

def esc_text(t):
    return (t.replace('\\', '\x05').replace('&', '\\&').replace('%', '\\%').replace('#', '\\#')
             .replace('_', '\\_').replace('\x05', '\\'))

def inline(t):
    # protect math and code
    store = []
    def keep(x):
        store.append(x); return f'\x01{len(store)-1}\x02'
    def code(c):
        if ' ' in c or '#' in c:
            return '\\texttt{' + c.replace('\\', '\\textbackslash{}').replace('_', '\\_').replace('#', '\\#').replace('{', '\\{').replace('}', '\\}') + '}'
        return '\\id{' + c + '}'
    t = re.sub(r'`([^`]*)`', lambda m: keep(code(m.group(1))), t)
    t = re.sub(r'\$[^$]+\$', lambda m: keep(m.group(0)), t)
    t = re.sub(r'\*\*\[TODO(.*?)\]\*\*', lambda m: '\x03' + m.group(1).lstrip(' :') + '\x04', t)
    t = re.sub(r'\[([^\]]+)\]\((https?://[^)]+)\)', lambda m: keep('\\href{' + m.group(2).replace('%', '\\%').replace('#', '\\#') + '}{' + esc_text(m.group(1)) + '}'), t)
    t = re.sub(r'\[(\d+(?:, \d+)*)\]', lambda a: keep('\\cite{'+','.join('r'+n for n in a[1].split(', '))+'}'), t)
    t = esc_text(t)
    t = re.sub(r'\*\*(.+?)\*\*', r'\\textbf{\1}', t)
    t = re.sub(r'(?<![\w*])\*(?!\s)(.+?)(?<!\s)\*(?![\w*])', r'\\emph{\1}', t)
    t = t.replace('\x03', '\\todo{').replace('\x04', '}')
    t = t.replace('“', '``').replace('”', "''").replace('∎', '')
    while '\x01' in t:
        t = re.sub(r'\x01(\d+)\x02', lambda m: store[int(m.group(1))], t)
    return t

# ---------- block conversion ----------
ENV = {'Theorem': 'theorem', 'Lemma': 'lemma', 'Proposition': 'proposition', 'Corollary': 'corollary',
       'Definition': 'definition', 'Remark': 'remark'}
out_l, i, n = [], 0, len(L)
sec = sub = thm = tab = fig = 0
appendix = False
errors = []

def secnum():
    return chr(64 + sec) if appendix else str(sec)

def table_rows(j):
    rows = []
    while j < n and L[j].startswith('|'):
        cells = [c.strip() for c in L[j].strip().strip('|').split('|')]
        if not all(re.fullmatch(r'-+', c) for c in cells):
            rows.append(cells)
        j += 1
    return rows, j

def emit_table(num, cap, rows, longt=False):
    k = len(rows[0])
    body = [' & '.join(inline(c) for c in r) + r'\\' for r in rows[1:]]
    head = ' & '.join(inline(c) for c in rows[0]) + r'\\'
    if longt:
        spec = r'@{}>{\raggedright\arraybackslash}p{.105\linewidth}>{\raggedright\arraybackslash}p{.234\linewidth}>{\raggedright\arraybackslash}p{.60\linewidth}@{}'
        return ['{\\small\\begin{longtable}{' + spec + '}', '\\caption{' + capt(cap) + '}\\label{tab:' + num + '}\\\\',
                '\\toprule', head, '\\midrule\\endfirsthead', '\\toprule', head, '\\midrule\\endhead',
                '\\bottomrule\\endfoot'] + body + ['\\end{longtable}}']
    return ['\\begin{table}[!htbp]', '\\centering', '\\caption{' + capt(cap) + '}\\label{tab:' + num + '}',
            ('\\small\\setlength{\\tabcolsep}{5pt}' if num=='4' else '\\small\\setlength{\\tabcolsep}{4pt}'), '\\begin{tabular}{@{}' + 'l' * k + '@{}}\\toprule', head, '\\midrule'] + body + \
           ['\\bottomrule', '\\end{tabular}', '\\end{table}']

def para_block(j):
    """collect lines until blank; return converted text and next index (math displays kept)."""
    buf = []
    while j < n and L[j].strip() != '':
        buf.append(L[j]); j += 1
    return buf, j

def convert_lines(lines):
    """convert a list of markdown lines (paragraphs, displays, lists) to LaTeX lines."""
    res, k, inlist = [], 0, False
    while k < len(lines):
        ln = lines[k]
        if ln.strip() == '$$':
            m = []
            k += 1
            while lines[k].strip() != '$$':
                m.append(lines[k]); k += 1
            k += 1
            body = '\n'.join(m)
            tg = re.search(r'\\tag\{([^}]*)\}', body)
            if tg:
                res += ['\\begin{equation*}', body.strip(), '\\end{equation*}']
            else:
                res += ['\\[', body.strip(), '\\]']
            continue
        mm = re.match(r'(\d+)\. (.*)', ln)
        if mm:
            if not inlist:
                res.append('\\begin{enumerate}'); inlist = True
            res.append('\\item ' + inline(mm.group(2)))
            k += 1; continue
        if ln.strip() == '':
            if inlist and not (k + 1 < len(lines) and (re.match(r'\d+\. ', lines[k + 1]) or lines[k + 1].strip() == '$$' or (lines[k+1].strip() and not lines[k+1].startswith(('**', '*Proof'))))):
                pass
            res.append(''); k += 1; continue
        res.append(inline(ln)); k += 1
    if inlist:
        res.append('\\end{enumerate}')
    return res

def close_lists(block):
    # an enumerate opened inside a statement closes at the end of that statement
    return block

title = re.sub(r'^#\s*', '', L[0]).strip()
i = 1
title_todo = ''
front = []
while i < n and not L[i].startswith(('### Abstract','### Resumen','## 1.')):
    if L[i].startswith('**[TODO') and not title_todo:
        title_todo = inline(L[i].strip())
    elif L[i].startswith('**Juan Pablo'):
        pass
    elif L[i].strip():
        front.append(inline(L[i].strip().rstrip('\\ ').strip()))
    i += 1

out_l.append('\\hypersetup{pdfauthor={Juan Pablo Traverso Gianini},pdftitle={' + re.sub(r'\$K_\{3,2\}\$', 'K3,2', title) + '},pdflang={en-US},colorlinks=true,linkcolor=blue,urlcolor=blue,citecolor=blue}')
out_l.append('\\title{' + title.replace(' under Poisson',r'\\under Poisson') + '}')
out_l.append('\\author{Juan Pablo Traverso Gianini\\\\\\small Independent researcher, Santiago, Chile\\\\\\small \\href{mailto:jtraverso@gmail.com}{jtraverso@gmail.com}\\\\\\small \\href{https://orcid.org/0009-0003-6068-4096}{ORCID 0009-0003-6068-4096}}')
if companion:
    out_l[-1] = r'\author{Juan Pablo Traverso Gianini}'
    out_l[-2] = r'\title{Formal companion\\[4pt]\large Residual factors and repair costs under Poisson moment bounds}'
out_l.append('\\date{}')
out_l.append('\\begin{document}')
out_l.append('\\raggedbottom\\maketitle')
out_l.append('\\begin{center}' + '\\\\\n'.join(front) + '\n\\end{center}')

bib = []
in_refs = False
while i < n:
    ln = L[i]
    if ln.startswith('## ') or ln.startswith('### '):
        h = ln.lstrip('#').strip()
        lvl = 2 if ln.startswith('## ') else 3
        mA = re.match(r'Appendix ([A-Z])\. (.*)', h)
        mN = re.match(r'(\d+)\. (.*)', h)
        mS = re.match(r'(\d+|[A-Z])\.(\d+)\. (.*)', h)
        if h == 'References':
            in_refs = True; i += 1; continue
        if mA:
            if not appendix:
                out_l.append('\\appendix'); appendix = True; sec = 0
            sec += 1; sub = 0; thm = 0
            if mA.group(1) != secnum(): errors.append(('appendix', h))
            out_l.append('\\section{' + inline(mA.group(2)) + '}\\label{sec:' + secnum() + '}')
        elif lvl == 2 and mN:
            sec += 1; sub = 0; thm = 0
            if mN.group(1) != secnum(): errors.append(('section', h))
            out_l.append('\\section{' + inline(mN.group(2)) + '}\\label{sec:' + secnum() + '}')
        elif mS:
            sub += 1
            if f'{mS.group(1)}.{mS.group(2)}' != f'{secnum()}.{sub}': errors.append(('subsection', h))
            hh=inline(mS.group(3))
            if '$' in hh:
                hh=r'\texorpdfstring{'+hh+'}{'+hh.replace('$','').replace(r'\ge48',' at least 48')+'}'
            out_l.append('\\subsection{' + hh + '}')
        else:
            out_l.append('\\subsection*{' + inline(h) + '}')
        i += 1; continue
    if in_refs:
        mb = re.match(r'\[(\d+)\] (.*)', ln)
        if mb:
            bib.append('\\bibitem{r' + mb.group(1) + '} ' + inline(mb.group(2).rsplit(' ',1)[0]) + r'\par\nobreak\url{' + mb.group(2).rsplit(' ',1)[1] + '}')
        elif ln.startswith('**[TODO'):
            bib.append('\x00' + inline(ln))
        i += 1; continue
    me = re.match(r'(?:> )?\*\*(Theorem|Lemma|Proposition|Corollary|Definition|Remark) ([0-9A-Z.]+)\*\*(?: \((.*?)\))?\.\s*(.*)', ln)
    mm = re.match(r'> \*\*Main Theorem\*\*(?: \((.*?)\))?\.\s*(.*)', ln)
    if me or mm:
        if me:
            thm += 1
            env = ENV[me.group(1)]
            if me.group(2) != f'{secnum()}.{thm}': errors.append(('env', me.group(1), me.group(2), f'{secnum()}.{thm}'))
            opt, first = me.group(3), me.group(4)
        else:
            env, opt, first = 'mainthm', mm.group(1), mm.group(2)
        block = [first] if first.strip() else []
        i += 1
        while True:
            seg = L[i]
            done = not seg.strip()
            if seg.strip() or not done:
                block.append(seg)
            i += 1
            if done: break
        out_l.append('\\Needspace{10\\baselineskip}' if 'Theorem 4.2**' in ln or 'Theorem 6.2**' in ln else '\\Needspace{5\\baselineskip}')
        out_l.append('\\begin{' + env + '}' + (f'[{inline(opt)}]' if opt else ''))
        out_l += convert_lines(block)
        out_l.append('\\end{' + env + '}')
        continue
    mp = re.match(r'\*Proof( sketch| of [^*]*?)?(?: \((.*?)\))?\.\*\s*(.*)', ln)
    if mp:
        opt = ('Proof' + mp.group(1)) if mp.group(1) else mp.group(2)
        block = [mp.group(3)]
        while '∎' not in block[-1]:
            i += 1; block.append(L[i])
        i += 1
        out_l.append('\\begin{proof}' + (f'[{inline(opt)}]' if opt else ''))
        conv = convert_lines(block)
        conv[-1] = conv[-1].rstrip() + ' \\qedhere' if not conv[-1].strip().endswith('\\]') else conv[-1]
        out_l += conv
        out_l.append('\\end{proof}')
        continue
    mf = re.match(r'> \*\*Figure (\d+)\.\*\* (.*)', ln)
    if mf:
        fig += 1
        if mf.group(1) != str(fig): errors.append(('figure', mf.group(1)))
        i += 1
        while i < n and (L[i].strip() == '' or L[i].startswith('|') or L[i].startswith(('*(', '!['))):
            i += 1
        out_l += ['\\begin{figure}[!htbp]', '\\centering', f'\\input{{figures/fig{fig}.tex}}',
                  '\\caption{' + capt(mf.group(2)) + '}\\label{fig:' + str(fig) + '}', '\\end{figure}', '']
        continue
    mt = re.match(r'\*\*Table (\d+)\.\*\* (.*)', ln)
    if mt:
        tab += 1
        if mt.group(1) != str(tab): errors.append(('table', mt.group(1)))
        j = i + 1
        while L[j].strip() == '': j += 1
        rows, j = table_rows(j)
        out_l += emit_table(mt.group(1), mt.group(2), rows, longt=appendix)
        out_l.append('')
        i = j; continue
    if ln.startswith('```lean'):
        code = []
        i += 1
        while not L[i].startswith('```'):
            code.append(L[i].replace('{', '\\{').replace('}', '\\}').replace('∧', '\\(\\land\\)')); i += 1
        i += 1
        out_l += ['{\\small\\begin{alltt}'] + code + ['\\end{alltt}}']
        continue
    if ln.strip() == '$$':
        blk = [ln]; i += 1
        while L[i].strip() != '$$':
            blk.append(L[i]); i += 1
        blk.append(L[i]); i += 1
        out_l += convert_lines(blk)
        continue
    if re.match(r'\d+\. ', ln):
        blk = []
        while i < n and L[i].strip():
            blk.append(L[i]); i += 1
        out_l += convert_lines(blk)
        continue
    if ln.strip() == '':
        out_l.append(''); i += 1; continue
    if ln.startswith('<!--'):
        i += 1; continue
    out_l.append(inline(ln)); i += 1

if bib:
    out_l.append('\\begin{thebibliography}{10}\n\\small\n\\setlength{\\itemsep}{1.5pt}')
    out_l += [b for b in bib if not b.startswith('\x00')]
    out_l.append('\\end{thebibliography}')
    out_l += [b[1:] for b in bib if b.startswith('\x00')]
out_l.append('\\end{document}')

txt = PREAMBLE + '\n'.join(out_l) + '\n'
txt = re.sub(r'\n{3,}', '\n\n', txt)
if es:
    txt=txt.replace('pdflang={en-US}','pdflang={es-CL}').replace('Independent researcher','Investigador independiente').replace('Proof of ','Demostración de ').replace(' at least 48',' al menos 48')
    txt=txt.replace("Demostración de teorema","Demostración del teorema").replace("Proof sketch","Esquema de demostración")
    txt=re.sub(r'figures/fig(\d)\.tex',r'figures/fig\1es.tex',txt)
open(out, 'w', encoding='utf-8', newline='\n').write(txt)
assert not errors,errors
print('sections', sec, 'tables', tab, 'figures', fig, 'numbering errors:', errors)
for env in ['theorem', 'lemma', 'proposition', 'corollary', 'definition', 'remark', 'proof', 'enumerate', 'table', 'figure', 'equation*']:
    a, b = txt.count('\\begin{' + env + '}'), txt.count('\\end{' + env + '}')
    if a != b: print('UNBALANCED', env, a, b)
