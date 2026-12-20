module

public import PoissonReserve.Paper1.ComposedTails
public import Mathlib.Tactic.NormNum

/-!
# Exact rational values of the Paper 1 examples

The theorems taking a `FactorialReserve` at `18351/(200000*48)` are conditional on that
reserve, which is not proved in Lean yet. The numerical comparisons are unconditional.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1

theorem overload_value_atlas :
    (384425 / 36099 : ℝ) ^ 16 * degreeProfile (18351 / 200000 / 48) 16 /
      (Nat.descFactorial 26 16 : ℝ) < 1 / 5000 := by
  norm_num [degreeProfile, Finset.prod_range_succ, Nat.descFactorial]

/-- The R020 reserve `1/(91 s)` does not reach the same budget at this degree. -/
theorem overload_value_r020 :
    1 / 5000 < (384425 / 36099 : ℝ) ^ 16 * degreeProfile (1 / 91 / 48) 16 /
      (Nat.descFactorial 26 16 : ℝ) := by
  norm_num [degreeProfile, Finset.prod_range_succ, Nat.descFactorial]

theorem composition_value_atlas :
    (2 * (384425 / 36099) : ℝ) ^ 32 * degreeProfile (18351 / 200000 / 96) 32 /
      (Nat.descFactorial 52 32 : ℝ) < 7 / 10 ^ 8 := by
  norm_num [degreeProfile, Finset.prod_range_succ, Nat.descFactorial]

/-- P10 example, conditional on the announced reserve at `s = 48`. -/
theorem overload_example {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω]
    {μ : Ω → ℝ} {M : Ω → Finset ι} (h : FactorialReserve μ M (18351 / 200000 / 48) 96)
    (F : Finset ι) (hF : ∑ e ∈ F, marginalMass μ M e = 384425 / 36099) :
    eventMass μ (fun ω => 26 ≤ (M ω ∩ F).card) < 1 / 5000 := by
  have hb := h.overload F 26 16 (by norm_num) (by norm_num)
  rw [hF] at hb
  exact hb.trans_lt overload_value_atlas

end PoissonReserve.Paper1
