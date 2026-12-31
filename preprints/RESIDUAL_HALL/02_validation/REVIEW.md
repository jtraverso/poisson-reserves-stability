# Verification record · Preprint 1.0

The publication of December 31, 2026 retains the mathematical statements, budgets, and Lean sources of the second review. The author approved release. The recorded checks do not constitute independent peer review.

## Findings and scope

- The repair operation restores a spent matching edge. The example with n = 10 and q = k = 5 now explicitly gives 15 off-diagonal pairs that permit extension if different moves are allowed. The theorem makes no optimality claim for that alternative repair problem.
- [General center](../05_formalization/lean/PaperTwoPreprint.lean) proves the extension equivalence in the full graph for any simple center. The bounded-degree witness is quantified after the center, while the layout is fixed before it.
- [Reserve ceiling](../05_formalization/lean/PaperTwoPreprint.lean) verifies the two strict lower bounds in the paragraph after Corollary 4.3. The ceiling concerns the two laws jointly. Theorem 4.2 retains its sufficient lower bound on the mean. Numerical trials below it do not prove an extension.
- The [statement map](../06_proof_ledger/README.md) also covers the derivation of (10) and the projection to Lemma 6.1. Theorem 5.1 uses a shorter written proof by independent proposals. Lean establishes the same conclusion by the exact law.
- The public dependencies [Paper 1](https://github.com/jtraverso/poisson-reserves-stability) and [matching specification](https://github.com/jtraverso/poisson-matchings) are identified separately from the included source archive. The guides refer to the archive by relative path. Historical records inside it retain their original text and checksums.
- The article and companion distinguish the matching and general cases, use different local indices in (10) and (11), and distinguish polynomial degree from cycle length. See the [literature report](LITERATURE.md) for citation checks.

## Evidence

The [baseline compilation log](build.txt) records the earlier clean 205-module build. This audit verified the source plan, all 205 output digests, and the 13 unchanged extension modules. The [baseline audit](lean-replay.txt) with its nine WECR checks is retained. Due to memory pressure, duplicate builds were stopped. [The incremental check](extensions.txt) uses the exact source of the combined root followed by signature and axiom queries for all 195 declarations outside the base archive. The full clean procedure is supplied separately. The [full signature queries for the extensions](declarations.txt) and [axiom inventory](axioms.json) accompany the baseline archive. The [warning inventory](warnings.txt) contains 37 baseline warnings and two warnings from the new root. The latter are at the same lines in the verification input and in the root. The build uses compiled external dependencies.

The [rational checks](arithmetic.txt) and [Certo and incidence replay](numbers-replay.txt) include the endpoint checks and reproduce the previous comparisons. Both PDFs were generated from Markdown with Tectonic. Page inspection, font embedding, bounds, equation and theorem numbering, and the 14 printed reference links were checked. The host Fontconfig message did not prevent font embedding.

## Integration count and release files

The line `PASS 6 modules, 32 declarations` in the unchanged [base log](lean-replay.txt) counts the six files listed in `poisson-residual-hall-review/check.py`. The seventh integration module, `PaperTwoFrozen.lean`, imports the proofs and supplies no additional declarations. Table 2 of the companion includes that root in the module count.

The [public edition](https://github.com/jtraverso/poisson-reserves-stability/tree/residual-hall-v1.0/preprints/RESIDUAL_HALL) and [Zenodo record](https://doi.org/10.5281/zenodo.25771804) provide the manuscript, companion, rational checker, and frozen sources. The [clean build workflow](https://github.com/jtraverso/poisson-reserves-stability/actions/workflows/residual-hall.yml) is separate from the incremental verification recorded here.
