# Poisson reserves for marked matchings in networks of $K_{3,2}$ blocks

**Juan Pablo Traverso Gianini** · [ORCID](https://orcid.org/0009-0003-6068-4096) · **Preprint 1.0** · December 27, 2026 · [v1.0](https://github.com/jtraverso/poisson-reserves-stability/tree/v1.0) · [Read on alphaXiv / Leer en alphaXiv](https://www.alphaxiv.org/abs/2612.poisson-reserves-marked-matchings)

**[Read the paper in English](01_manuscript/poisson_reserves_en.pdf) · [Leer el artículo en español](01_manuscript/poisson_reserves_es.pdf)**

For the redirection and rescue laws, the factorial moments of marked matchings improve on the Poisson bound even when some edges are positively correlated. In a complete network of $s$ blocks, both laws admit the reserve $18351/(200000s)=0.091755/s$ through degree $2s$ for every nonnegative activity. An eight-block example bounds the optimal common numerator from above. Its exact value remains open.

Las leyes de redirección y rescate conservan sus marginales exactas. El artículo acota la mejor constante común por $18351/200000\le g^*\le 58/553$. En un ejemplo de 48 bloques, la proposición 7.4 da $\Pr(X+2Y\ge 42)<0.000099537$ para dos conjuntos disjuntos de 24 aristas fijados antes del muestreo.

**[Zenodo · 6 PDF](https://zenodo.org/records/25700866)** · [DOI 10.5281/zenodo.25700866](https://doi.org/10.5281/zenodo.25700866) · [Full archive / Paquete completo (ZIP)](https://github.com/jtraverso/poisson-reserves-stability/releases/download/v1.0/poisson-reserves-1.0.zip)

## Read the paper / Leer el artículo

| Document / Documento | English | Español |
|---|---|---|
| Manuscript / Artículo | [PDF](01_manuscript/poisson_reserves_en.pdf) · [Markdown](01_manuscript/poisson_reserves_en.md) · [LaTeX](01_manuscript/poisson_reserves_en.tex) | [PDF](01_manuscript/poisson_reserves_es.pdf) · [Markdown](01_manuscript/poisson_reserves_es.md) · [LaTeX](01_manuscript/poisson_reserves_es.tex) |
| Formal companion / Guía de la formalización | [PDF](05_formalization/companion_en.pdf) · [Markdown](05_formalization/companion_en.md) · [LaTeX](05_formalization/companion_en.tex) | [PDF](05_formalization/companion_es.pdf) · [Markdown](05_formalization/companion_es.md) · [LaTeX](05_formalization/companion_es.tex) |
| Proof ledger / Índice de pruebas | [PDF](06_proof_ledger/proof_ledger_en.pdf) · [Markdown](06_proof_ledger/proof_ledger_en.md) · [LaTeX](06_proof_ledger/proof_ledger_en.tex) | [PDF](06_proof_ledger/proof_ledger_es.pdf) · [Markdown](06_proof_ledger/proof_ledger_es.md) · [LaTeX](06_proof_ledger/proof_ledger_es.tex) |

The English manuscript is the reference edition. La edición española conserva la numeración, las fórmulas y las referencias.

## Check the proof / Verificar la prueba

The proof snapshot for this edition is [paper1-lean-r3-20261227](https://github.com/jtraverso/poisson-reserves-stability/tree/paper1-lean-r3-20261227). The Lean project on `main` has continued to evolve. The sharper weighted estimate in Proposition 7.4 follows in the text from two applications of Theorem 3.1. The accompanying scripts check the numerical comparisons.

Para reproducir el resultado formal, use las fuentes congeladas del artículo. La proposición 7.4 se demuestra en el texto y se comprueba con aritmética exacta y Certo. El índice delimita el alcance de las 120 declaraciones auditadas.

| Material | Scope / Alcance |
|---|---|
| [Mathematical review](02_validation/mathematical-review.md) · [Coverage](02_validation/MANUSCRIPT-COVERAGE.md) | The gate comparison, bank charge, two ranges and the two-block exception. |
| [Frozen Lean tree](https://github.com/jtraverso/poisson-reserves-stability/tree/10d06090f97a1b0be074efcdfdd79296c249807c) · [Source ZIP](05_formalization/lean-source.zip) | Lean 4.35.0-rc3. The archive contains the project, dependency pins and audit commands. |
| [Build](https://github.com/jtraverso/poisson-reserves-stability/actions/runs/52134293688) · [Log](05_formalization/lean.log) · [Index](05_formalization/ledger.json) | 23 fully printed types and 120 separate axiom checks. |
| [Proposition 7.4](02_validation/WEIGHTED.md) · [Table 4](03_reproducibility/poisson_min.py) | Exact integer boundary scores, Certo tests and rational enclosure. |
| [Reproduction](03_reproducibility/README.md) · [Bibliography](02_validation/REFERENCES.md) | The formal proof and the historical atlas have different partitions. |
| [SHA-256](04_integrity/manifest_sha256.txt) · [Technical audit](../../publication/AUDIT.md) | Integrity of the edition and scope of the checks. |

## Reproduction / Reproducción

Use Python 3.12 from the [repository root](../../README.md). Desde la raíz de una copia limpia, ejecute

~~~sh
python -m pip install -r preprints/POISSON_RESERVES/03_reproducibility/requirements.txt
python -B scripts/verify_publication.py
~~~

For a new Lean build, follow the [companion](05_formalization/companion_en.md). Para recompilar Lean, siga la [guía](05_formalization/companion_es.md).

[Edition notes](RELEASE_NOTES.md) · [Citation](../../CITATION.cff) · [Attribution](../../NOTICE.md) · [Publication record](../../publication/README.md)
