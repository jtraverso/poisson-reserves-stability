# Formal companion

Poisson reserves for marked matchings · Juan Pablo Traverso Gianini · Preprint 1.0

Frozen revision `10d06090f97a1b0be074efcdfdd79296c249807c`.

## What the proof guarantees

Theorem 3.1 covers every admissible network and nonnegative activity for each of the two laws. The scale is the exact output intensity. At degree two the deficit is at least 0.091755 divided by the number of blocks. The eight-block limit gives the upper endpoint 58/553 for the common numerator. The interval remains open between these endpoints.

Read Appendix B before Section 4.2. The conditioning keeps the marks, respects rejected edges, and uses fixed injections. Once the inclusion bound is available, compression preserves intensity. The two-bank model in Section 6 has its own sampling law. For one row its rank is one.

## Following the bank comparison

Equation (7) charges the joint cost of rescue triggers before taking the product of second-moment norms. See `PoissonReserve/Paper1/GateAwareTransfer.lean`. The helper is present in the frozen source and is outside the list of individual axiom queries. Equation (8) uses the time-one specialization of `gateAwareCost_bound` in `PoissonReserve/Paper1/BankCharge.lean`. Lean covers bank parameters from 13 onward. The paper gives a direct proof for the needed range starting at 167.

Lean uses 866 warm records and 2,208 rays plus the one-block argument. The 1,938 records and 2,209 rays in Section 8 belong to an alternate rational computation. Only the former partition enters the formal proof.

For Proposition 7.4 the event is fixed before sampling. Both coefficients use the same outcome. Their combination gives an upper bound below 0.000099537. The separate interval in Table 4 encloses the minimum of the Poisson comparator. Its Taylor evaluation is an auxiliary arithmetic check.

## Reproduce the formal audit

Extract `lean-source.zip` on Linux and run the following from its root with elan and the pinned dependencies. The first build needs access to Mathlib.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build PoissonReserveSolution PoissonReserveChallenge PoissonReserve
python3 checks/audit.py
~~~

Run 52134293688 used a build cache. The audit compared 23 fully printed types and checked the axiom dependencies of 120 distinct declarations. The specification placeholders in Challenge are separate from the proof imported by Solution. Compare `lean.log` and `ledger.json`.

## From paper to code

Names are relative to PoissonReserve.Paper1, except R019 and R020, which start in PoissonReserve.

| Location | Declaration |
|---|---|
| 2.1, 2.2 Exact marginals | `R019.markedRedirection_marginal_exact`, `R019.markedPath_marginal_nat` |
| Sec. 2.4 Marginal ceiling | `R020.markedArchitecture_poisson_optimum_91` |
| 3.1 Universal reserve | `paper1_main2` |
| 3.2 Universal interval | `WitnessP8Univ.optimal_common_constant_interval_univ` |
| 3.3 Degree two | `Gamma2.physical_gamma2`, `Gamma2.gamma2_optimal` |
| Sec. 4.2 Transfer | `rescue_from_auxiliary`, `redirection_from_auxiliary` |
| (7) Gate comparison | `markedPath_gate_aware_comparison` |
| (8) Bank charge | `gateAwareCost_bound` |
| 4.1 Contraction | `contraction_principle`, `uniform_contraction` |
| Sec. 4.5 Warm window | `WarmMerge2.warm_obligation2`, `SectionFour.warmTreeUsedRecords` |
| Sec. 4.6 Finite bridge | `RayCert.finiteBridge`, `SectionFour.finiteBridgeRows_interval_count` |
| 4.2 Optimal reserve | `rescue27_exact_reserve`, `redirection27_exact_reserve`, `twoBlockOptimalReserve_isGreatest` |
| Sec. 5 Witness and limit | `WitnessP8.aux_degree_two_exact`, `WitnessP8.witness_normalized_tendsto` |
| 6.1 Two banks | `TwoBanks.twoBank_uniform_optimal`, `TwoBanks.twoBank_adaptive_reserve`, `LP.lp_exact` |
| 7.1 Overload | `FactorialReserve.overload` |
| 7.2 Composition | `composed_binomial_moment`, `futureLoad_adaptive_budget`, `composed_common_rate_moment` |
| 7.3 Weighted loads | `FactorialReserve.weighted_load`, `FactorialReserve.weighted_load_lt_poisson` |
| Sec. 7.3 Single coefficient | `weighted_example_r3` |
| 7.4 Two coefficients | `WeightedPair.eventBound`, `WeightedPair.combine`, `weighted_example_pair` |
| Sec. 7 Cycle | `exists_network_48_192`, `cycle_overload`, `cycle_composition`, `cycle_weighted` |
| B.2, B.3 Input law | `R019.markedJoint_factorization`, `R019.inputLaw_inclusion_formula`, `R019.markedJoint_conditional_independence` |
| B.4 One edge | `R019.markedInput_formula4_given_P` |
| B.5 Bank comparison | `R019.marked_bank_requirement_density_domination` |
| (B.4) Exact mass | `marked_bank_exact`, `physicalRequirement_exact_mass` |
