# Technical audit · Preprint 1.0

**Scope** · This report covers the GitHub edition. The automatic checks below apply to the payload identified by the [manifest](../preprints/POISSON_RESERVES/04_integrity/manifest_sha256.txt). Run the [verifier](../scripts/verify_publication.py) from an extracted copy.

| Control | Result | Evidence |
|---|---|---|
| Zenodo publication | PASS | [DOI 10.5281/zenodo.25700866](https://doi.org/10.5281/zenodo.25700866) identifies the [public preprint](https://zenodo.org/records/25700866). All six PDF checksums match the GitHub v1.0 archive. The full archive is hosted on GitHub. |
| Frozen source and recorded proof | PASS | 887 source hashes. The tag paper1-lean-r3-20261227 and [successful build](https://github.com/jtraverso/poisson-reserves-stability/actions/runs/52134293688) point to 10d06090f97a1b0be074efcdfdd79296c249807c. |
| Types and axioms | PASS | 23 fully printed target types and 120 distinct dependency reports, including the declaration with no axioms. |
| Manuscript against R4 | PASS | [Statement and display comparison](../preprints/POISSON_RESERVES/02_validation/source-comparison.json). The two additional rows of Table 5 distinguish a source helper from an individually audited theorem. |
| Language concordance | PASS | Both editions contain 1,486 mathematical expressions after normalizing translated text inside formulas, 87 displays, 14 tags, 19 numbered statements and one unnumbered main theorem. All 22 references match. |
| Forward differences | PASS | The [independent calculation](../preprints/POISSON_RESERVES/03_reproducibility/differences.py) uses the defining product at five odd bank parameters. All 8,346 admissible index pairs satisfy the corrected recurrence. |
| Companion and proof ledger | PASS | Both language editions reproduce the 120 names, comparison flags and axiom counts of the JSON ledger in Markdown and TeX. |
| Arithmetic | PASS | Table 4, numerical optimum bracket, weighted tests with negative controls, regenerated figure data and exact two-block JSON. |
| Reference counts | PASS | Separate historical atlas, bridge and two-bank receipts checked against the reported counts. |
| Production | PASS | Six PDFs, 73 pages rendered, six editable Markdown sources and six TeX files. The English manuscript has 31 pages and the Spanish translation has 32. Each contains three figures and five tables. No overfull boxes, missing characters or unresolved LaTeX references in the build logs. |

Unauthenticated GitHub requests confirmed public access to the three proof revisions in Section 8, the frozen tag and the successful build record. The package preserves the [selected audit transcript](../preprints/POISSON_RESERVES/05_formalization/lean.log) and [declaration data](../preprints/POISSON_RESERVES/05_formalization/ledger.json) independently of the hosted logs.

The recorded Lean build reused a cache. No fresh independent Lean compilation, peer review or new run of the 2,027,127 historical polynomial leaves is claimed. The Certo Math 0.41.0 scripts verify the rational comparisons in the weighted example. The coverage check records the earlier Certo Math 0.40.0 receipts. For editorial decisions and the DOI see [release conditions](RELEASE_GATE.md).
