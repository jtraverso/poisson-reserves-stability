module

public import PoissonReserve.RescueScalarDefinitions
public import PoissonReserve.RescueFiniteDefinitions
public import Mathlib.Tactic.IntervalCases


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem rescueCoarseBudget_antitone (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    rescueCoarseBudget y ≤ rescueCoarseBudget x := by
  have hy : 0 < y := hx.trans_le hxy
  unfold rescueCoarseBudget
  apply (div_le_div_iff₀ (by positivity : 0 < 32 * y ^ 3)
    (by positivity : 0 < 32 * x ^ 3)).mpr
  have hpos : 0 ≤ (y - x) * (48 * x * y * (x + y) + 107 * (x ^ 2 + x * y + y ^ 2)) := by
    apply mul_nonneg (sub_nonneg.mpr hxy)
    positivity
  nlinarith

theorem rescueCoarseBudget_general (s d : ℝ) (hs : 15 ≤ s) (hd : (7 * s - 2) / 2 ≤ d) :
    rescueCoarseBudget d ≤ 11 / (1200 * s) := by
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by linarith
  have hx : 0 ≤ s - 15 := by linarith
  have hy : 0 ≤ d - (7 * s - 2) / 2 := by linarith
  have hp : 0 ≤ 15092*(s-15)^3 + 12936*(s-15)^2*(d-(7*s-2)/2) +
      464604*(s-15)^2 + 3696*(s-15)*(d-(7*s-2)/2)^2 +
      323088*(s-15)*(d-(7*s-2)/2) + 3683916*(s-15) +
      352*(d-(7*s-2)/2)^3 + 54384*(d-(7*s-2)/2)^2 +
      1936776*(d-(7*s-2)/2) + 1657988 := by positivity
  have heq : 352*d^3-1200*s*(48*d+107) =
      15092*(s-15)^3 + 12936*(s-15)^2*(d-(7*s-2)/2) +
      464604*(s-15)^2 + 3696*(s-15)*(d-(7*s-2)/2)^2 +
      323088*(s-15)*(d-(7*s-2)/2) + 3683916*(s-15) +
      352*(d-(7*s-2)/2)^3 + 54384*(d-(7*s-2)/2)^2 +
      1936776*(d-(7*s-2)/2) + 1657988 := by ring
  unfold rescueCoarseBudget
  apply (div_le_div_iff₀ (by positivity : 0 < 32*d^3) (by positivity : 0 < 1200*s)).mpr
  nlinarith [heq]

theorem rescueCoarseBudget_cutoff (s : ℕ) (hs : 1 ≤ s) (hs14 : s ≤ 14) :
    0 < rescueFiniteCutoff s ∧
    rescueCoarseBudget (rescueFiniteCutoff s) ≤ 11 / (1200 * (s : ℝ)) := by
  interval_cases s <;> norm_num [rescueFiniteCutoff, rescueCoarseBudget]

theorem rescueCoarseBudget_above_cutoff (s d : ℕ) (hs : 1 ≤ s) (hs14 : s ≤ 14)
    (hd : rescueFiniteCutoff s ≤ d) :
    rescueCoarseBudget d ≤ 11 / (1200 * (s : ℝ)) := by
  have hc := rescueCoarseBudget_cutoff s hs hs14
  have hc0 : (0 : ℝ) < rescueFiniteCutoff s := by exact_mod_cast hc.1
  have hcd : (rescueFiniteCutoff s : ℝ) ≤ d := by exact_mod_cast hd
  exact (rescueCoarseBudget_antitone _ _ hc0 hcd).trans hc.2

end PoissonReserve.R019
