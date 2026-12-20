module

public import PoissonReserve.RescuePathAlgebra


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

/-- Bounds are uniform in every physical degree and remain valid on a larger real domain. -/
theorem repairHazard_bounds (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    0 < repairHazard d j ∧ repairHazard d j ≤ 1 / d ∧ 1 / d ≤ 1/5 := by
  have hd0 : 0 < d := by linarith
  have hd3 : 0 < d - 3 := by linarith
  have hA : 0 < rescueTransferA d j := by unfold rescueTransferA; nlinarith
  unfold repairHazard
  refine ⟨div_pos hd3 hA, ?_, ?_⟩
  · apply (div_le_div_iff₀ hA hd0).mpr
    unfold rescueTransferA
    nlinarith
  · exact one_div_le_one_div_of_le (by norm_num) hd

theorem repairSurvival_bounds (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    4/5 ≤ repairSurvival d j ∧ repairSurvival d j ≤ 1 := by
  have h := repairHazard_bounds d j hd hj
  unfold repairSurvival
  constructor <;> linarith

theorem repairGateMean_bounds (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    3/4 ≤ repairGateMean d j ∧ repairGateMean d j ≤ 1 := by
  have h := repairSurvival_bounds d j hd hj
  unfold repairGateMean
  constructor <;> linarith

def rescueRefinedTrigger (d j : ℝ) : ℝ := repairSurvival d j / (d * R016.gainFactor d)
def rescueRefinedAlpha (d j t : ℝ) : ℝ := repairGateMean d j + t * rescueRefinedTrigger d j / 4
def rescueRefinedTime (d j t : ℝ) : ℝ :=
  (repairSurvival d j - t * rescueRefinedTrigger d j / 4) / rescueRefinedAlpha d j t
def rescueRefinedVariance (d j t : ℝ) : ℝ := 1 +
  3 * (repairHazard d j ^ 2 + t ^ 2 * rescueRefinedTrigger d j ^ 2) /
    (16 * rescueRefinedAlpha d j t ^ 2)

theorem rescueRefinedTrigger_bounds (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    1 / d ≤ rescueRefinedTrigger d j ∧ rescueRefinedTrigger d j ≤ 1 := by
  have ha := repairHazard_bounds d j hd hj
  have hq := repairSurvival_bounds d j hd hj
  have hL := R016.gain_lower_bound d hd
  have hd0 : 0 < d := by linarith
  have hL0 : 0 < R016.gainFactor d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hgap : R016.gainFactor d ≤ repairSurvival d j := by
    unfold R016.gainFactor repairSurvival
    have hz : 0 ≤ 3 / (8 * d * (d - 2)) := by positivity
    linarith
  unfold rescueRefinedTrigger
  constructor
  · apply (div_le_div_iff₀ hd0 (mul_pos hd0 hL0)).mpr
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hgap hd0.le
  · apply (div_le_one (mul_pos hd0 hL0)).mpr
    have h := mul_le_mul_of_nonneg_right hd hL0.le
    nlinarith

theorem rescuePathMarginal_pos (d t : ℝ) (hd : 5 ≤ d) (ht : 0 ≤ t) :
    0 < rescuePathMarginal d t := by
  have h := R016.endpoint_uniform_lower d hd
  unfold rescuePathMarginal
  have hd0 : 0 < d := by linarith
  positivity

theorem rescue_intensity_cross_identity (d j : ℝ) (hd : d ≠ 0) (hd2 : d - 2 ≠ 0) :
    repairSurvival d j * R016.endpointMarginal d -
      R016.gainFactor d * rescueRowMean d j 0 0 =
      (1 / d - repairHazard d j) / 8 +
      (3 + repairSurvival d j) / (64 * d * (d - 2)) := by
  unfold repairSurvival R016.endpointMarginal R016.gainFactor rescueRowMean
  field_simp
  ring

end PoissonReserve.R019
