# Poisson reserves for marked matchings in networks of $K_{3,2}$ blocks

**Juan Pablo Traverso Gianini** · [ORCID](https://orcid.org/0009-0003-6068-4096) · **Preprint 1.0** · December 27, 2026 · [v1.0](https://github.com/jtraverso/poisson-reserves-stability/tree/v1.0) · [Read on alphaXiv / Leer en alphaXiv](https://www.alphaxiv.org/abs/2612.poisson-reserves-marked-matchings)

**[Read the paper in English](preprints/POISSON_RESERVES/01_manuscript/poisson_reserves_en.pdf) · [Leer el artículo en español](preprints/POISSON_RESERVES/01_manuscript/poisson_reserves_es.pdf)**

For the redirection and rescue laws, the factorial moments of marked matchings improve on the Poisson bound even when some edges are positively correlated. In a complete network of $s$ blocks, both laws admit the reserve $18351/(200000s)=0.091755/s$ through degree $2s$ for every nonnegative activity. An eight-block example bounds the optimal common numerator from above. Its exact value remains open.

Las leyes de redirección y rescate conservan sus marginales exactas. El artículo acota la mejor constante común por $18351/200000\le g^*\le 58/553$. En un ejemplo de 48 bloques, la proposición 7.4 da $\Pr(X+2Y\ge 42)<0.000099537$ para dos conjuntos disjuntos de 24 aristas fijados antes del muestreo.

**[Zenodo · 6 PDF](https://zenodo.org/records/25700866)** · [DOI 10.5281/zenodo.25700866](https://doi.org/10.5281/zenodo.25700866) · [Full archive / Paquete completo (ZIP)](https://github.com/jtraverso/poisson-reserves-stability/releases/download/v1.0/poisson-reserves-1.0.zip)

[Paper and supporting files / Artículo y anexos](preprints/POISSON_RESERVES/README.md) · [Proof coverage](preprints/POISSON_RESERVES/02_validation/MANUSCRIPT-COVERAGE.md) · [Edition notes](preprints/POISSON_RESERVES/RELEASE_NOTES.md)

## Paper 2 · Residual factors and repair costs under Poisson moment bounds

**Preprint 1.0 · December 31, 2026** · [DOI 10.5281/zenodo.25771804](https://doi.org/10.5281/zenodo.25771804) · [Zenodo](https://zenodo.org/records/25771804) · [Release](https://github.com/jtraverso/poisson-reserves-stability/releases/tag/residual-hall-v1.0) · [Read on alphaXiv / Leer en alphaXiv](https://www.alphaxiv.org/abs/2612.residual-factors-poisson-moment-bounds) · [Poster](publication/residual-hall/poster.png) ([PDF](publication/residual-hall/poster.pdf))

[Manuscript](preprints/RESIDUAL_HALL/01_manuscript/residual_hall_en.pdf) · [Formal companion](preprints/RESIDUAL_HALL/05_formalization/companion_en.pdf) · [Sources and verification](preprints/RESIDUAL_HALL/README.md) · [Clean Lean build · PASS](https://github.com/jtraverso/poisson-reserves-stability/actions/runs/52978744595) · [Verification record](publication/residual-hall/README.md)

For the same two budgets, the universal moment bounds guarantee 23 and 45 colors. The private moment bounds give 25 and 50. The rescue law itself permits 26 and 51.

El segundo artículo relaciona la extensión de precoloraciones con el costo de reparar los cuartetos gastados. El manuscrito y el companion están disponibles en inglés.

## Read the paper / Leer el artículo

| Document / Documento | English | Español |
|---|---|---|
| Manuscript / Artículo | [PDF](preprints/POISSON_RESERVES/01_manuscript/poisson_reserves_en.pdf) · [Markdown](preprints/POISSON_RESERVES/01_manuscript/poisson_reserves_en.md) · [LaTeX](preprints/POISSON_RESERVES/01_manuscript/poisson_reserves_en.tex) | [PDF](preprints/POISSON_RESERVES/01_manuscript/poisson_reserves_es.pdf) · [Markdown](preprints/POISSON_RESERVES/01_manuscript/poisson_reserves_es.md) · [LaTeX](preprints/POISSON_RESERVES/01_manuscript/poisson_reserves_es.tex) |
| Formal companion / Guía de la formalización | [PDF](preprints/POISSON_RESERVES/05_formalization/companion_en.pdf) · [Markdown](preprints/POISSON_RESERVES/05_formalization/companion_en.md) · [LaTeX](preprints/POISSON_RESERVES/05_formalization/companion_en.tex) | [PDF](preprints/POISSON_RESERVES/05_formalization/companion_es.pdf) · [Markdown](preprints/POISSON_RESERVES/05_formalization/companion_es.md) · [LaTeX](preprints/POISSON_RESERVES/05_formalization/companion_es.tex) |
| Proof ledger / Índice de pruebas | [PDF](preprints/POISSON_RESERVES/06_proof_ledger/proof_ledger_en.pdf) · [Markdown](preprints/POISSON_RESERVES/06_proof_ledger/proof_ledger_en.md) · [LaTeX](preprints/POISSON_RESERVES/06_proof_ledger/proof_ledger_en.tex) | [PDF](preprints/POISSON_RESERVES/06_proof_ledger/proof_ledger_es.pdf) · [Markdown](preprints/POISSON_RESERVES/06_proof_ledger/proof_ledger_es.md) · [LaTeX](preprints/POISSON_RESERVES/06_proof_ledger/proof_ledger_es.tex) |

The English manuscript is the reference edition. La edición española conserva la numeración, las fórmulas y las referencias.

## Check the proof / Verificar la prueba

The proof snapshot for this edition is [paper1-lean-r3-20261227](https://github.com/jtraverso/poisson-reserves-stability/tree/paper1-lean-r3-20261227). The Lean project on `main` has continued to evolve. The sharper weighted estimate in Proposition 7.4 follows in the text from two applications of Theorem 3.1. The accompanying scripts check the numerical comparisons.

Para reproducir el resultado formal, use las fuentes congeladas del artículo. La proposición 7.4 se demuestra en el texto y se comprueba con aritmética exacta y Certo. El índice delimita el alcance de las 120 declaraciones auditadas.

| Material | Scope / Alcance |
|---|---|
| [Mathematical review](preprints/POISSON_RESERVES/02_validation/mathematical-review.md) · [Coverage](preprints/POISSON_RESERVES/02_validation/MANUSCRIPT-COVERAGE.md) | The gate comparison, bank charge, two ranges and the two-block exception. |
| [Frozen Lean tree](https://github.com/jtraverso/poisson-reserves-stability/tree/10d06090f97a1b0be074efcdfdd79296c249807c) · [Source ZIP](preprints/POISSON_RESERVES/05_formalization/lean-source.zip) | Lean 4.35.0-rc3. The archive contains the project, dependency pins and audit commands. |
| [Build](https://github.com/jtraverso/poisson-reserves-stability/actions/runs/52134293688) · [Log](preprints/POISSON_RESERVES/05_formalization/lean.log) · [Index](preprints/POISSON_RESERVES/05_formalization/ledger.json) | 23 fully printed types and 120 separate axiom checks. |
| [Proposition 7.4](preprints/POISSON_RESERVES/02_validation/WEIGHTED.md) · [Table 4](preprints/POISSON_RESERVES/03_reproducibility/poisson_min.py) | Exact integer boundary scores, Certo tests and rational enclosure. |
| [Reproduction](preprints/POISSON_RESERVES/03_reproducibility/README.md) · [Bibliography](preprints/POISSON_RESERVES/02_validation/REFERENCES.md) | The formal proof and the historical atlas have different partitions. |
| [SHA-256](preprints/POISSON_RESERVES/04_integrity/manifest_sha256.txt) · [Technical audit](publication/AUDIT.md) | Integrity of the edition and scope of the checks. |

## Reproduction / Reproducción

Use a fresh copy with Python 3.12. Desde la raíz de una copia limpia, ejecute

~~~sh
python -m pip install -r preprints/POISSON_RESERVES/03_reproducibility/requirements.txt
python -B scripts/verify_publication.py
~~~

For a new Lean build, follow the [companion](preprints/POISSON_RESERVES/05_formalization/companion_en.md). Para recompilar Lean, siga la [guía](preprints/POISSON_RESERVES/05_formalization/companion_es.md).

[Edition notes](preprints/POISSON_RESERVES/RELEASE_NOTES.md) · [Citation](CITATION.cff) · [Attribution](NOTICE.md) · [Publication record](publication/README.md)


## Lean project

The following figures describe the formal results and their hypotheses. See the [paper index](preprints/POISSON_RESERVES/README.md) for the additional weighted calculation in the manuscript.

The two marked
laws have a common factorial reserve of $18351/(200000s)$ for every complete
network of $s\geq 1$ blocks embedded in a bank on $d+1$ vertices, with odd
$d\geq 5$. The law parameters lie in $[0,1]$. The coefficient bounds apply
to nonnegative loads up to rank $2s$, and higher coefficients vanish. A
degree-two bound and the eight-block witness bracket the optimal universal
numerator between $18351/200000$ and $58/553$.

For $s=2,d=7$, the greatest common reserve is $22425197419/365142833064$.
The two lower bounds use exact pair polynomials through the rank-four support,
with a kernel-checked Bernstein certificate for the quadratic form and scalar
bounds at degrees three and four. The explicit rescue witness at time zero
attains equality at degree two. This sharp reserve applies only to that pair. The optimal universal
numerator remains between the bounds above.

The two-bank results concern finite row and column types of sizes $s$ and
$d$ and a normalized nonnegative three-type law at each row. At $s=1$ and
$d\geq1$, rank one admits every reserve. For $1\leq s\leq d$ there is a
uniform reserve $(d-s)/(s(d-1))$ through rank $s$. Its upper bound applies
when $s\geq2$, one fixed bank type has positive mass at every row, and the
candidate reserve has rank at least two. At $s=d=1$ the uniform formula is
zero under Lean's convention for division by zero. The two-level inequality
requires $2\leq j\leq s\leq d$. The adaptive bound requires nonnegative bank
shares summing to at most one and the displayed degreewise slack inequality in
`twoBank_adaptive_reserve`. For equal intensity shares across all three types,
the rank-16 result at $(16,32)$ uses $(34393/40000)/16$ and the rank-48
result at $(48,96)$ uses $(425919/500000)/48$.

The load examples use the rescue law at time one on complete 48-block networks
with 192 bank vertices. A fixed set of 48 edges has overload at level 26 below
$195248083\cdot10^{-12}$. Every fixed set has zero tail above level 96. Two
independent stages with a 48-edge set for each stage have total-load tail at
level 52 below $6005924\cdot10^{-14}$ and $6010737\cdot10^{-14}$, by the real
and integer capacity methods respectively. The frozen Lean proof also gives the following two bounds. Disjoint 24-edge sets carrying
costs one and two have tail at level 42 below $160249\cdot10^{-9}$ and
$9/50000$. The existence theorem asserts that such a network exists. Its proof uses a cycle.

`PoissonReserveChallenge.lean` states the compared declarations.
`PoissonReserveSolution.lean` imports their proofs and `comparator.json` lists
the comparison targets. The finite bridge and the warm coverage tree evaluate
rational data with the Lean kernel. The reference checker in the preprint
uses a separate certificate route. The registered dependency
PALOMAR-2026-12-11-000022 supplies `PoissonMatching.inclusionMass`.

Lean checks 866 records in the warm atlas and 1698 leaves in its coverage tree.
The leaves use every record index. The finite bridge checks 2208 rays for
$2\leq s\leq47$, 89 finite rows with 897 time intervals, and 18 root rows.
The single-block case uses its explicit bound. The corresponding declarations
and the `Final2` axiom audit are recorded under `checks/`.

The toolchain and dependencies are pinned in `lean-toolchain` and
`lake-manifest.json`. The manual Palomar preflight workflow checks the full
project and Comparator on the selected commit before submission.

The library is distributed under Apache-2.0. Claude Code and Codex assisted
with the Lean work and auditing under the author's direction.

### Build the working Lean project

Use the pinned Lean toolchain and the committed Lake manifest from the repository root.

~~~sh
lake exe cache get
lake build
lake env lean checks/ComparedAxioms.lean.txt
~~~

The Challenge contains statement placeholders for comparison. Its only import
is Mathlib. The solution imports the proofs. The comparison covers 23 theorems.
All definitions have explicit bodies in the Challenge, so the comparator
configuration leaves no definitions for the solution to choose. The historical checks in
checks/ concern the research development. The Actions run for a given commit
is the evidence for the public package at that commit.
