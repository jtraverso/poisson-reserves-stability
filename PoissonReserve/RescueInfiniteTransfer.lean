module

public import PoissonReserve.RescueScalarDefinitions


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

/-- Exact inequality underlying the coarse comparison in both physical regions. -/
theorem rescue_transfer_difference_nonneg (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    if 3 * j - 3 ≤ d then 0 ≤ rescueTransferDifference d j (d - 2 * j + 2) 1
    else 0 ≤ rescueTransferDifference d j d 3 := by
  split_ifs with hregion
  · have h := rescue_transfer_polynomial_low (j - 2) (d - 3 * j + 3)
      (by linarith) (by linarith)
    convert h using 1
    congr 1 <;> ring
  · have h := rescue_transfer_polynomial_high (d - 3) (j - (d + 3) / 3)
      (by linarith) (by linarith)
    convert h using 1
    congr 1 <;> ring

theorem rescue_transfer_quotient_bound (d j L C : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (hL : 0 < L) (hC : 0 ≤ C)
    (hcert : 0 ≤ rescueTransferDifference d j L C) :
    1 - j * rescueCoarseBudget d ≤
      rescuePathMarginal d 1 ^ 2 / rescueCoarseIntensitySquare d j (C / L) 1 := by
  rw [rescue_coarse_ratio_identity d j L C hd hj hL hC]
  have hden := rescueTransfer_denominator_pos d j L C hd hj hL hC
  have hd0 : 0 < 32 * d ^ 3 := by positivity
  unfold rescueTransferDifference at hcert
  apply (le_div_iff₀ hden).mpr
  apply (mul_le_mul_iff_right₀ hd0).mp
  unfold rescueCoarseBudget
  have heq : (1 - j * ((48 * d + 107) / (32 * d ^ 3))) *
      rescueTransferDenominator d j L C * (32 * d ^ 3) =
      (32 * d ^ 3 - (48 * d + 107) * j) * rescueTransferDenominator d j L C := by
    have hdne : d ≠ 0 := by linarith
    field_simp
  rw [mul_comm (32 * d ^ 3), heq]
  nlinarith

def rescueCoarseTrigger (d j : ℝ) : ℝ := min (1 / (d - 2 * j + 2)) (3 / d)

theorem rescueCoarseTrigger_regions (d j : ℝ) (hd : 5 ≤ d) (hphysical : 2 * j ≤ d + 1) :
    rescueCoarseTrigger d j =
      if 3 * j - 3 ≤ d then 1 / (d - 2 * j + 2) else 3 / d := by
  have hden : 0 < d - 2 * j + 2 := by linarith
  have hd0 : 0 < d := by linarith
  unfold rescueCoarseTrigger
  split_ifs with hregion
  · apply min_eq_left
    apply (div_le_div_iff₀ hden hd0).mpr
    linarith
  · apply min_eq_right
    apply (div_le_div_iff₀ hd0 hden).mpr
    linarith

theorem rescue_infinite_loss_bound (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j)
    (hphysical : 2 * j ≤ d + 1) :
    1 - j * rescueCoarseBudget d ≤
      rescuePathMarginal d 1 ^ 2 /
        rescueCoarseIntensitySquare d j (rescueCoarseTrigger d j) 1 := by
  have hcert := rescue_transfer_difference_nonneg d j hd hj
  rw [rescueCoarseTrigger_regions d j hd hphysical]
  split_ifs at hcert ⊢ with hregion
  · exact rescue_transfer_quotient_bound d j (d - 2 * j + 2) 1 hd hj
      (by linarith) (by norm_num) hcert
  · exact rescue_transfer_quotient_bound d j d 3 hd hj (by linarith) (by norm_num) hcert

end PoissonReserve.R019
