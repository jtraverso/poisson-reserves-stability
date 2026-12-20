module

public import PoissonReserve.RescueTransferPolynomials
public import PoissonReserve.ProfileSpendingSquared


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

/-- Degree-dependent avoidance hazard of the actual matching bank. -/
def repairHazard (d j : ℝ) : ℝ := (d - 3) / rescueTransferA d j
def repairSurvival (d j : ℝ) : ℝ := 1 - repairHazard d j
def repairGateMean (d j : ℝ) : ℝ := (3 + repairSurvival d j) / 4

def rescuePathMarginal (d t : ℝ) : ℝ := R016.endpointMarginal d + t / (36 * d)
def rescueRowMean (d j c t : ℝ) : ℝ := 2/9 - 7 * repairHazard d j / 72 + t * c / 36

def rescueCoarseVariance (d j c t : ℝ) : ℝ :=
  1 + 3 * (repairHazard d j ^ 2 + t ^ 2 * c ^ 2) / (16 * repairGateMean d j ^ 2)
def rescueCoarseIntensitySquare (d j c t : ℝ) : ℝ :=
  rescueCoarseVariance d j c t * rescueRowMean d j c t ^ 2

def rescueCoarseBudget (d : ℝ) : ℝ := (48 * d + 107) / (32 * d ^ 3)

/-- Denominators are strictly positive throughout the domain of either certificate. -/
theorem rescueTransfer_denominator_pos (d j L C : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (hL : 0 < L) (hC : 0 ≤ C) :
    0 < rescueTransferDenominator d j L C := by
  have hd3 : 0 < d - 3 := by linarith
  have hA : d - 3 < rescueTransferA d j := by
    unfold rescueTransferA
    nlinarith
  have hA0 : 0 < rescueTransferA d j := by linarith
  have hG : 0 < rescueTransferG d j := by unfold rescueTransferG; linarith
  have hP : 0 < rescueTransferP d j L C := by
    unfold rescueTransferP
    have ha : 0 < 16 * rescueTransferA d j - 7 * (d - 3) := by linarith
    have hpos := mul_pos ha hL
    have hnonneg := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hA0.le
    nlinarith
  have hH : 0 < rescueTransferH d j L C := by
    unfold rescueTransferH
    have hpos := mul_pos (sq_pos_of_pos hG) (sq_pos_of_pos hL)
    nlinarith [mul_nonneg (sq_nonneg (d - 3)) (sq_nonneg L),
      mul_nonneg (sq_nonneg C) (sq_nonneg (rescueTransferA d j))]
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  unfold rescueTransferDenominator
  positivity

theorem rescuePathMarginal_endpoint_rational (d : ℝ) (hd : d ≠ 0) (hd2 : d - 2 ≠ 0) :
    rescuePathMarginal d 1 = rescueTransferR d / (144 * d * (d - 2)) := by
  unfold rescuePathMarginal R016.endpointMarginal rescueTransferR
  field_simp
  ring

theorem repairGateMean_rational (d j : ℝ) (hA : rescueTransferA d j ≠ 0) :
    repairGateMean d j = rescueTransferG d j / (4 * rescueTransferA d j) := by
  unfold repairGateMean repairSurvival repairHazard rescueTransferG
  field_simp
  ring

theorem rescueCoarseIntensitySquare_rational (d j L C : ℝ)
    (hA : rescueTransferA d j ≠ 0) (hG : rescueTransferG d j ≠ 0) (hL : L ≠ 0) :
    rescueCoarseIntensitySquare d j (C / L) 1 =
      rescueTransferH d j L C * rescueTransferP d j L C ^ 2 /
        (5184 * rescueTransferA d j ^ 2 * rescueTransferG d j ^ 2 * L ^ 4) := by
  unfold rescueCoarseIntensitySquare rescueCoarseVariance rescueRowMean
  rw [repairGateMean_rational d j hA]
  unfold repairHazard rescueTransferH rescueTransferP
  field_simp
  ring

theorem rescue_coarse_ratio_identity (d j L C : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (hL : 0 < L) (hC : 0 ≤ C) :
    rescuePathMarginal d 1 ^ 2 / rescueCoarseIntensitySquare d j (C / L) 1 =
      rescueTransferNumerator d j L C / rescueTransferDenominator d j L C := by
  have hd0 : d ≠ 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by linarith
  have hApos : 0 < rescueTransferA d j := by unfold rescueTransferA; nlinarith
  have hA := ne_of_gt hApos
  have hG : rescueTransferG d j ≠ 0 := by
    unfold rescueTransferG rescueTransferA
    nlinarith
  have hden := ne_of_gt (rescueTransfer_denominator_pos d j L C hd hj hL hC)
  rw [rescuePathMarginal_endpoint_rational d hd0 hd2,
    rescueCoarseIntensitySquare_rational d j L C hA hG (ne_of_gt hL)]
  unfold rescueTransferNumerator rescueTransferDenominator at *
  field_simp
  ring

end PoissonReserve.R019
