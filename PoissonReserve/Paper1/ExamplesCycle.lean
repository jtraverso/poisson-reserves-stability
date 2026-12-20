module

public import PoissonReserve.Paper1.ExamplesP10P12
public import PoissonReserve.Paper1.CycleNetwork

/-!
# P10–P12 on the concrete cycle of 48 blocks (non-vacuity of the examples)

The hypotheses of `ExamplesP10P12` (48 blocks, 192 vertices, resources of 48 or 24 + 24
edges) are met by the explicit network `cycleNet`, embedding `cycleEmb` and resources
`cycleResource = {u_i c_i^0}`, `cycleLow`, `cycleHigh` of `SOBRECARGA-091755.md`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

/-- P10 on the cycle: `Pr(X_F ≥ 26) < 1.95248083·10⁻⁴ < 2·10⁻⁴`. -/
theorem cycle_overload :
    eventMass (markedPathWeight cycleNet cycleEmb ((191 : ℕ) : ℝ) 1)
      (fun ω => 26 ≤ (markedPathOutput cycleNet cycleEmb ω ∩ cycleResource).card) <
        195248083 / 10 ^ 12 :=
  overload_example_unconditional cycleNet cycleEmb cycle_card_B cycle_card_V cycleResource
    cycleResource_card

/-- P11 on two independent copies of the cycle: `Pr(X₁ + X₂ ≥ 52) < 6.005924·10⁻⁸`. -/
theorem cycle_composition :
    eventMass (pathWeight (fun _ _ => markedPathWeight cycleNet cycleEmb ((191 : ℕ) : ℝ) 1)
        (fun _ _ _ => ()) 2 0 ())
      (fun ω => 52 ≤ pathLoad (fun _ _ _ => ())
        (fun _ _ ω => (markedPathOutput cycleNet cycleEmb ω ∩ cycleResource).card) 2 0 () ω) <
        6005924 / 10 ^ 14 :=
  composition_example_common_rate cycleNet cycleEmb cycle_card_B cycle_card_V
    (fun _ => cycleResource) (fun _ => cycleResource_card)

/-- P11, integer capacities `524 + 524`: `< 6.010737·10⁻⁸`. -/
theorem cycle_composition_integer :
    eventMass (pathWeight (fun _ _ => markedPathWeight cycleNet cycleEmb ((191 : ℕ) : ℝ) 1)
        (fun _ _ _ => ()) 2 0 ())
      (fun ω => 52 ≤ pathLoad (fun _ _ _ => ())
        (fun _ _ ω => (markedPathOutput cycleNet cycleEmb ω ∩ cycleResource).card) 2 0 () ω) <
        6010737 / 10 ^ 14 :=
  composition_example_integer cycleNet cycleEmb cycle_card_B cycle_card_V
    (fun _ => cycleResource) (fun _ => cycleResource_card)

/-- P12 on the cycle: `Pr(W ≥ 42) < 1.60249·10⁻⁴`. -/
theorem cycle_weighted :
    eventMass (markedPathWeight cycleNet cycleEmb ((191 : ℕ) : ℝ) 1)
      (fun ω => 42 ≤ ∑ e ∈ markedPathOutput cycleNet cycleEmb ω, twoLevelCost cycleLow cycleHigh e) <
        160249 / 10 ^ 9 :=
  weighted_example cycleNet cycleEmb cycle_card_B cycle_card_V cycleLow cycleHigh cycle_disjoint
    cycleLow_card cycleHigh_card

/-- P12 on the cycle with the majorant `(1 + Λ/524)^524`: `< 9/50000`. -/
theorem cycle_weighted_binomial :
    eventMass (markedPathWeight cycleNet cycleEmb ((191 : ℕ) : ℝ) 1)
      (fun ω => 42 ≤ ∑ e ∈ markedPathOutput cycleNet cycleEmb ω, twoLevelCost cycleLow cycleHigh e) <
        9 / 50000 :=
  weighted_example_binomial cycleNet cycleEmb cycle_card_B cycle_card_V cycleLow cycleHigh
    cycle_disjoint cycleLow_card cycleHigh_card

end PoissonReserve.Paper1
