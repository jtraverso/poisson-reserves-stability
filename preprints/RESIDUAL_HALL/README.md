# Residual factors and repair costs under Poisson moment bounds

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 31, 2026**

[DOI 10.5281/zenodo.25771804](https://doi.org/10.5281/zenodo.25771804) · [Zenodo](https://zenodo.org/records/25771804) · [Release](https://github.com/jtraverso/poisson-reserves-stability/releases/tag/residual-hall-v1.0) · [Verification script](03_reproducibility/check.py) · [alphaXiv](https://www.alphaxiv.org/abs/2612.residual-factors-poisson-moment-bounds) · [Poster](https://github.com/jtraverso/poisson-reserves-stability/blob/main/publication/residual-hall/poster.png) ([PDF](https://github.com/jtraverso/poisson-reserves-stability/blob/main/publication/residual-hall/poster.pdf))

[Manuscript PDF](01_manuscript/residual_hall_en.pdf) · [Markdown](01_manuscript/residual_hall_en.md) · [Formal companion](05_formalization/companion_en.pdf) · [Combined Lean sources](05_formalization/README.md)

For capacity-feasible matching centers the number of spent edges determines the minimum number of prescribed quartet reversals. At each fixed budget, sharpening the moment caps accounts for most of the increase in guaranteed demand. Retaining the actual rescue law adds one more color in each example.

| Designated edges | Universal moments | Private moments | Rescue law |
|---|---|---|---|
| 48 | 23 | 25 | 26 |
| 96 | 45 | 50 | 51 |

The private column is unchanged if one uses the optimal common reserve or the sharp upper bound in every degree. These are upper constraints, not exact moment equalities. The three columns use the same resource and marginal.

## Verification guide

- [Review record](02_validation/REVIEW.md) describes the evidence and the integration module count.
- [Literature report](02_validation/LITERATURE.md) compares the claims with prior work.
- [Reproduction](03_reproducibility/README.md) gives the build and arithmetic commands.
- [Manifest](04_integrity/SHA256SUMS) covers every package file except itself.
- [Formalization](05_formalization/README.md) gives the base archive, the fourteen additional modules and the audit instructions.
- [Statement map](06_proof_ledger/README.md) maps H1–H19, A1–A7 and the moment and cycle results, the general center, and the common reserve ceiling to the text.

## Scope

[Theorem 3.1 in Lean](05_formalization/lean/PaperTwoPreprint.lean) treats arbitrary simple centers in the full graph. The repair count uses spent matching quartets only. [Exact endpoint tests](05_formalization/lean/PaperTwoPreprint.lean) show why even the upper bound for a universal reserve common to the two laws of Paper 1 would leave the first column unchanged.

## General joint law

The [combined Lean root](05_formalization/lean/PaperTwoPreprint.lean) imports the original proofs and the full derivation of (10) for every cycle length at least three and every odd bank parameter at least four times the cycle length minus one. In [FairDirections](05_formalization/lean/FairDirections.lean), `joint_formula` uses the collision-free direction experiment. The proof of `sampler_averaging` applies the resulting identity to the original weighted sampler. The comparison across independent cycles remains specific to length 48 and bank order 192.

The package contains the 17-page article and 6-page companion in English, their sources, the formal development, and verification records. The complete source tree has 219 modules. The [incremental audit](05_formalization/README.md) reuses 218 unchanged modules and checks the combined root. Of the 219 modules, 120 belong to Paper 2 and supply 1,052 named declarations.

## Reproduction

[Clean Lean build](https://github.com/jtraverso/poisson-reserves-stability/actions/workflows/residual-hall.yml) · [Reproduction guide](03_reproducibility/README.md) · [SHA-256](04_integrity/SHA256SUMS)

Copyright © 2026 Juan Pablo Traverso Gianini. The author retains the rights to the manuscript and companion. The Lean sources are distributed under Apache 2.0.
