"""Generate the bilingual formal guides and proof indexes from the frozen ledger."""
from pathlib import Path as P
import re,json,shutil
p=P(__file__).resolve().parents[1]
a=p/'01_manuscript'
l=p/'05_formalization'
g=p/'06_proof_ledger'
ledger=json.loads((l/'ledger.json').read_text('utf8'))
def put(f,s):f.write_text(s,encoding='utf8',newline='\n')
for es in [False,True]:
 def tr(en,sp):return sp if es else en
 lang=tr('en','es')
 content=(a/('poisson_reserves_'+lang+'.md')).read_text('utf8')
 tb=content.split(tr('**Table 5.','**Tabla 5.'))[1].split('## ')[0]
 mapping=[tuple(x.strip() for x in line.strip('|').split('|')) for line in tb.splitlines() if line.startswith('|')][2:]
 assert len(mapping)==24
 for guide in [True,False]:
  dir=l if guide else g
  file=dir/(('companion_' if guide else 'proof_ledger_')+lang)
  title=tr('Formal companion','Guía de la formalización') if guide else tr('Proof ledger','Índice de pruebas')
  subtitle=tr('Poisson reserves for marked matchings','Reservas de Poisson para emparejamientos marcados')
  md=['# '+title,subtitle+' · Juan Pablo Traverso Gianini · Preprint 1.0']
  tex=[r'\input{../01_manuscript/series_en}',r'\hypersetup{pdflang={'+tr('en-US','es-CL')+r'},pdfauthor={Juan Pablo Traverso Gianini},pdftitle={'+title+r'},colorlinks=true,urlcolor=blue}',r'\title{'+title+r'\\[4pt]\large '+subtitle+r'}\author{Juan Pablo Traverso Gianini}\date{Preprint 1.0}\begin{document}\raggedbottom\maketitle']
  def para(s):
   md.append(s)
   tex.append(re.sub(r'§([^§]+)§',lambda x:r'\path{'+x[1]+'}',s))
  def head(s):md.append('## '+s);tex.append(r'\section*{'+s+'}')
  def table(rows,headers):
   md.append('| '+' | '.join(headers)+' |\n|---|---|\n'+'\n'.join('| '+i+' | '+v+' |' for i,v in rows))
   h=' & '.join(headers)+r'\\\midrule '
   tex.append(r'{\small\begin{longtable}{@{}>{\raggedright\arraybackslash}p{.265\linewidth}>{\raggedright\arraybackslash}p{.70\linewidth}@{}}\toprule '+h+r'\endfirsthead\toprule '+h+r'\endhead\bottomrule\endfoot'+'\n'+'\n'.join(i+' & '+re.sub('§([^§]+)§',lambda m:r'\path{'+m[1]+'}',v)+r'\\' for i,v in rows)+r'\end{longtable}}')
  para(tr('Frozen revision','Revisión congelada')+' §'+ledger['commit']+'§.')
  if guide:
   head(tr('What the proof guarantees','Qué garantiza la prueba'))
   para(tr('Theorem 3.1 covers every admissible network and nonnegative activity for each of the two laws. The scale is the exact output intensity. At degree two the deficit is at least 0.091755 divided by the number of blocks. The eight-block limit gives the upper endpoint 58/553 for the common numerator. The interval remains open between these endpoints.','El teorema 3.1 cubre toda red admisible y actividad no negativa para cada ley. La escala es la intensidad exacta de salida. En grado dos el déficit es al menos 0.091755 dividido por el número de bloques. El límite de ocho bloques da el extremo superior 58/553 para el numerador común. Su valor exacto sigue abierto.'))
   para(tr('Read Appendix B before Section 4.2. The conditioning keeps the marks, respects rejected edges, and uses fixed injections. Once the inclusion bound is available, compression preserves intensity. The two-bank model in Section 6 has its own sampling law. For one row its rank is one.','Conviene leer el apéndice B antes de la sección 4.2. El condicionamiento conserva las marcas, respeta los rechazos y usa inyecciones fijas. Una vez disponible la cota de inclusión, la compresión preserva la intensidad. El modelo de dos bancos de la sección 6 tiene su propia ley. Con una fila su rango es uno.'))
   head(tr('Following the bank comparison','Cómo seguir la comparación del banco'))
   para(tr('Equation (7) charges the joint cost of rescue triggers before taking the product of second-moment norms. See §PoissonReserve/Paper1/GateAwareTransfer.lean§. The helper is present in the frozen source and is outside the list of individual axiom queries. Equation (8) uses the time-one specialization of §gateAwareCost_bound§ in §PoissonReserve/Paper1/BankCharge.lean§. Lean covers bank parameters from 13 onward. The paper gives a direct proof for the needed range starting at 167.','La ecuación (7) carga el costo conjunto de los disparadores antes de tomar el producto de las normas de segundo momento. Véase §PoissonReserve/Paper1/GateAwareTransfer.lean§. El lema está en las fuentes congeladas y queda fuera de las consultas individuales de axiomas. La ecuación (8) aplica en tiempo uno §gateAwareCost_bound§ de §PoissonReserve/Paper1/BankCharge.lean§. Lean cubre parámetros del banco desde 13. El artículo da una prueba directa para el rango necesario desde 167.'))
   para(tr('Lean uses 866 warm records and 2,208 rays plus the one-block argument. The 1,938 records and 2,209 rays in Section 8 belong to an alternate rational computation. Only the former partition enters the formal proof.','Lean usa 866 registros cálidos y 2208 rayos más el argumento de un bloque. Los 1938 registros y 2209 rayos de la sección 8 corresponden a un cálculo racional alternativo. Solo la primera partición interviene en la prueba formal.'))
   para(tr('For Proposition 7.4 the event is fixed before sampling. Both coefficients use the same outcome. Their combination gives an upper bound below 0.000099537. The separate interval in Table 4 encloses the minimum of the Poisson comparator. Its Taylor evaluation is an auxiliary arithmetic check.','En la proposición 7.4 el suceso se fija antes del muestreo. Ambos coeficientes usan el mismo resultado. Su combinación da una cota superior inferior a 0.000099537. El intervalo de la tabla 4 acota el mínimo del comparador de Poisson. Su evaluación por Taylor es una comprobación aritmética auxiliar.'))
   head(tr('Reproduce the formal audit','Reproducción de la auditoría formal'))
   para(tr('Extract §lean-source.zip§ on Linux and run the following from its root with elan and the pinned dependencies. The first build needs access to Mathlib.','Extraiga §lean-source.zip§ en Linux y ejecute lo siguiente desde su raíz con elan y las dependencias fijadas. La primera compilación requiere acceso a Mathlib.'))
   code='sha256sum -c SHA256SUMS\nlake exe cache get\nlake build PoissonReserveSolution PoissonReserveChallenge PoissonReserve\npython3 checks/audit.py'
   md.append('~~~sh\n'+code+'\n~~~');tex.append('{\\small\\begin{verbatim}\n'+code+'\n\\end{verbatim}}')
   para(tr('Run 52134293688 used a build cache. The audit compared 23 fully printed types and checked the axiom dependencies of 120 distinct declarations. The specification placeholders in Challenge are separate from the proof imported by Solution. Compare §lean.log§ and §ledger.json§.','La ejecución 52134293688 usó caché de compilación. La auditoría comparó 23 tipos impresos íntegros y verificó las dependencias de axiomas de 120 declaraciones distintas. Los marcadores de la especificación Challenge quedan separados de la prueba importada por Solution. Consulte §lean.log§ y §ledger.json§.'))
   head(tr('From paper to code','Del artículo al código'))
   para(tr('Names are relative to PoissonReserve.Paper1, except R019 and R020, which start in PoissonReserve.','Los nombres son relativos a PoissonReserve.Paper1, salvo R019 y R020, relativos a PoissonReserve.'))
   table([(i.replace('§','Sec. ')+' '+k,d.replace(chr(96),'§').replace('§§','§')) for i,k,d in mapping],tr(['Location','Declaration'],['Ubicación','Declaración']))
  else:
   para(tr('The first column gives the index in the frozen JSON file, T for a type comparison and the number of axiom dependencies. The exact subset for each row is in §ledger.json§. The only permitted entries are §propext§, §Classical.choice§ and §Quot.sound§.','La primera columna indica el índice del archivo JSON congelado, T si se comparó el tipo y el número de dependencias de axiomas. El subconjunto exacto de cada fila está en §ledger.json§. Las únicas entradas admitidas son §propext§, §Classical.choice§ y §Quot.sound§.'))
   para(tr('The formal companion maps printed results to the source. This list records the 120 individual queries from run 52134293688, including all 23 type targets.','La guía vincula los resultados impresos con el código. Esta lista registra las 120 consultas individuales de la ejecución 52134293688, incluidos los 23 objetivos de tipos.'))
   table([(str(i)+(' T' if x['target'] else '')+' / '+str(len(x['axioms'])),'§'+x['name']+'§') for i,x in enumerate(ledger['declarations'],1)],tr(['ID / axioms','Fully qualified name'],['ID / axiomas','Nombre completo']))
  tex.append(r'\end{document}')
  put(file.with_suffix('.md'),'\n\n'.join(md).replace('§',chr(96))+'\n')
  put(file.with_suffix('.tex'),'\n\n'.join(tex)+'\n')
