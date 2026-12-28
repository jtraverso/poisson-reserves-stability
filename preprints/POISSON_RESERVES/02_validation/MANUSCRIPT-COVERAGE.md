# Proof coverage

| Location | Object checked | Evidence |
|---|---|---|
| §§2–3 and Appendix B | Input, repair, exact marginals, support compression and common reserve | [Companion](../05_formalization/companion_en.md) and Table 5 |
| (7) | Gate-aware comparison | [GateAwareTransfer.lean](https://github.com/jtraverso/poisson-reserves-stability/blob/10d06090f97a1b0be074efcdfdd79296c249807c/PoissonReserve/Paper1/GateAwareTransfer.lean), source helper outside the 120 individual queries |
| (8) | Bank charge at time one | [BankCharge.lean](https://github.com/jtraverso/poisson-reserves-stability/blob/10d06090f97a1b0be074efcdfdd79296c249807c/PoissonReserve/Paper1/BankCharge.lean), parameter at least 13 in Lean |
| §4.3 | Complete reciprocal pair | In SupportGeometry.lean, Reciprocal requires FullOOI on both blocks and an edge in each direction. The full support fixes this classification before conditioning. |
| §§4.3, 4.6 | Excess at the root | TopologyTensor.lean defines blockMu and topologyGain. The two endpoint rows rootOD0 and rootTD0 of BridgeFiniteRoute.lean use the limits 1/4 and 125/528 and the common coefficient 80265185000000 divided by 2900000 squared. |
| §§4.3–4.5 | Warm cover in Lean | 520 ordinary + 254 adaptive + 92 vertex records = 866. The 1,698 leaves reuse records. |
| §4.6 | Finite bridge in Lean | One block separately, then 2,208 rays. 89 rows cover 897 time intervals. Theorem 4.2 uses exact pair masses. |
| §§5–6 | Limit witness and separate star model | Eight blocks bound the numerator. The uniform two-bank optimum assumes positivity. Rank one is vacuous. |
| §7 | Load examples | [Table 4 rows 1–6](table4.log), [minimum](poisson_min.log), [single](load16.log) and [paired](mix.log) |
| §8 | Historical computation | 1,375 + 33 + 509 + 21 = 1,938 records. The 2,209 rays, 80 residual triples and 2,027,127 Certo leaves are historical counts. |

The [ledger](../05_formalization/ledger.json) records the frozen individual queries. The textual derivations and rounding checks are editorial additions. The 23 type targets do not correspond one-to-one to numbered items.
