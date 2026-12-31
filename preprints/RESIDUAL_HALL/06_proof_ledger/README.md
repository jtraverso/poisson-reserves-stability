# Statement map for Preprint 1.0

Source paths beginning with `poisson-residual-hall` are relative to the root of the [source archive](../05_formalization/frozen_sources.zip). The ledger (`poisson-residual-hall/LEDGER-Y-RUTA-LEAN.md`) and the integration record (`poisson-residual-hall/FREEZE.md`) fix the scope. Editorial numbering follows the exposition. The rows identify proof groups, not a one-to-one correspondence between prose sentences and declarations.

| Manuscript | Source | Invariant to check |
|---|---|---|
| Main Theorem and Table 1 | H13–H19 and the relay (`poisson-residual-hall/RELEVO-WECR.md`) | Outer columns, both strict budgets, fixed family, simultaneous demand and color maxima at q = 1. |
| Lemma 2.1 and (2) | H1–H7 (`poisson-residual-hall/lean/README.md`) | Labeled copies, initial feasibility, fixed resources. The text uses the classical integral flow proof. |
| Theorem 2.2 and Corollary 2.3 | H10–H12 (`poisson-residual-hall/hall-residual-nota.md`) | General degree formula with empty corner. Extra corner edges allowed in the small-k formula. Count-only repair needs the initial degree cap. |
| Theorem 3.1 | H13–H16 (`poisson-residual-hall/WECR-PRECOLORACION.md`) and relay (`poisson-residual-hall/RELEVO-WECR.md`) | Index 2, arbitrary exterior, feasible demand for matching repair, preserved crossings, distinct labels, natural relay indices even when k exceeds q. The earlier H9 restricted inventory is subsumed. |
| Proposition 4.1 | H17 and H18 (`poisson-residual-hall/lean/README.md`) | Feasible count law, exact mean, upper bounds, zero gaps. The subset lift concerns the resource only. |
| Corollary 4.3 and Table 2 | Uniform (`poisson-residual-hall/lean/ResidualHall/Uniform.lean`) and Relay (`poisson-residual-hall/lean/ResidualHall/Relay.lean`) | Simultaneous sharpness for two thresholds throughout the interval. The next-demand witnesses need not come from a bank. |
| Theorem 5.1 and Table 3 | H19 and the cycle law (`poisson-residual-hall-research/README.md`), RelayTable (`poisson-residual-hall-research/RelayTable.lean`) | Parameter one, independent banks, original private marginal, all 49 moments before convolution. |
| Lemma 6.1 at length 48 | A3 and A5 (`poisson-residual-hall-review/README.md`), Rotation (`poisson-residual-hall-research/Rotation.lean`) | Common unnormalized mass. Strict positivity uses r below 1/48. The interval test by itself allows equality. |
| Theorem 6.2 | Composition and A4 (`poisson-residual-hall-research/PROFILE.md`) | Independent product for sharpness. Conditional upper bound only for the requested weights and degrees. Ratios concern the extremal envelope. |
| Companion Theorem A.1 | A1 and A2 (`poisson-residual-hall-research/QUARTIC.md`), A6 (`poisson-residual-hall-review/Fifth.lean`) | Earlier coefficient bounds follow from positivity. Each new obstruction is uniform over cycle count with the previous terms fixed. |
| Companion Section 2 | A7 (`poisson-residual-hall-review/Reduced.lean`) | Six typeclass assumptions removed in three interfaces. Compatibility names remain in the archived audit count. |

The tighter cubic proof condition in A2 and earlier private rate estimates are intermediate derivations. The preprint uses the stronger numerical inputs of (19) for one proof through order five. The marginal, universal reserve of Paper 1 and strict budgets are unchanged.

## Full graph and common reserve

The [general center proof](../05_formalization/lean/PaperTwoPreprint.lean) fixes the coordinate maps, target relays, and color indexing before quantifying over the Boolean adjacency matrix. `center_any_iff` eliminates the arbitrary exterior. `center_criterion` combines the actual crossing capacities with the two support rectangles. `all_centers` gives the full-graph extension equivalence for a selection of at least qk central edges with degrees at most k. No matching-size assumption enters this equivalence. The matching repair assertion uses qk ≤ n and reverses spent quartets only. The example after Theorem 3.1 illustrates a different set of permitted moves.

The [ceiling proof](../05_formalization/lean/PaperTwoPreprint.lean) uses three-atom laws with optimizing orders 15 and 31. `ceiling_obstruction` certifies strict lower bounds on both attained maxima at the common ceiling. The weighted lift is `weighted_max`. Monotonicity in c in the text transfers these witnesses to smaller constants. The bound on the parameter shared by both laws is from [1], Theorem 3.2.

## Moment and profile extensions

All three extension results are imported by [PaperTwoR3](../05_formalization/lean/PaperTwoR3.lean). The older source tag remains unchanged.

| Result | Entry points | Scope and checks |
|---|---|---|
| Theorem 4.2 | [theorem42 and weighted_max](../05_formalization/lean/Maxima.lean), [threshold, three_atoms, weighted_attainment](../05_formalization/lean/Attainment.lean) | Exact mean, positive factorial caps, a ≥ 10, 2a+3 ≤ L ≤ n. One admissible law maximizes both objectives. The Lean parameter μ in this result denotes the total mean λ. |
| Low orders in (9) | [small_table](../05_formalization/lean/LowTable.lean), [combine](../05_formalization/lean/LowBounds.lean) | Kernel comparisons for 10 through 127, analytic proof from 128 onward. |
| Lemma 6.1 | [lemma61 and sampler48](../05_formalization/lean/Averaging.lean), [signature](../05_formalization/lean/CycleBand.lean), [rescue_cycle](../05_formalization/lean/CycleProjection.lean) | Normalized conditional identity, Hessian signature without symmetry, averaging with cyclic invariance. The projected argument is now linked to the sampler at all admissible sizes below. |
| Corollary 6.3 | [corollary63](../05_formalization/lean/Maxima.lean), [private48 and private96](../05_formalization/lean/Tariff.lean), [rational tests](../05_formalization/lean/TariffData.lean) | Both strict budgets at every demand. For the common coefficient and the degree envelope, separate witnesses need satisfy only upper bounds. |
| Theorem 5.1 | [Exact arithmetic](../03_reproducibility/check.py) and the original relay above | The short binomial estimate is a second written proof of an already formalized conclusion. |

The statements `all_caps`, `cap_endpoints` and `envelope_endpoints` in [Maxima](../05_formalization/lean/Maxima.lean) recover degrees zero and one from total mass and marginal. The formal optimizer thus needs explicit caps only from degree two onward.

The [audit report](../02_validation/extensions.txt) records the incremental check and [declaration inventory](../02_validation/axioms.json). See the [independent arithmetic](../02_validation/arithmetic.txt) for printed rounding.

## Preprint 1.0

The [joint root](../05_formalization/lean/PaperTwoPreprint.lean) imports the prior root and the following chain, then proves the general center criterion and the reserve ceiling comparisons. All declarations in this table are in `ResidualHall.General`.

| Claim | Source | What is checked |
|---|---|---|
| Physical model | [GeneralCycle](../05_formalization/lean/GeneralCycle.lean) | s ≥ 3, d odd, 4s ≤ d + 1. The extra vertices are outside the rows and columns. |
| Sampling law | [GeneralSampler](../05_formalization/lean/GeneralSampler.lean) | `normalized` applies the original marked law. `output_iff` reads the actual private edge. `exact_bank` cancels column swaps and integrates forced pairs. |
| Joint event | [GeneralSampler](../05_formalization/lean/GeneralSampler.lean) | `rejectEvent` requires proposals throughout T and unmarked bank hits throughout R. `equation10` proves the joint identity with the shared-row expectation for every R contained in T, including the empty set. |
| Independent directions | [FairDirections](../05_formalization/lean/FairDirections.lean) | `eta_coins` identifies the shared-row expectation with the probability of distinct targets under independent fair choices. `joint_formula` gives (10) in that form. |
| Retained private positions | [GeneralSampler](../05_formalization/lean/GeneralSampler.lean) and [FairDirections](../05_formalization/lean/FairDirections.lean) | `survives`, `sieve_output`, and `projected` identify actual output inclusions by inclusion and exclusion. `sampler_averaging` applies the cyclic inequality to those outputs for all degrees. |

The comparison of normalized ratios needed for the companion appendix is stated and checked there. The main text retains only the two comparisons needed for Theorem 6.2.
