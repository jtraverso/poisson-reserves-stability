module

public import PoissonReserve.RepairScalarDefinitions
public import PoissonReserve.RescuePathAlgebra


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem repairMarginal_pos (d h : ℝ) (hd : 5 ≤ d) (hh : 0 ≤ h) :
    0 < R016.redirectionMarginal d h := by
  have hg := R016.gain_lower_bound d hd
  have hd0 : 0 < d := by linarith
  have hdiv : 1 / (24 * d) ≤ 1/120 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  unfold R016.redirectionMarginal
  have hterm : 0 ≤ h / 18 * R016.gainFactor d := mul_nonneg (by positivity) (by linarith)
  linarith

theorem repair_eta_bounds (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    0 ≤ repairEta d j ∧ repairEta d j ≤ 1 := by
  have hq := repairSurvival_bounds d j hd hj
  have hq0 : 0 ≤ repairSurvival d j := by linarith
  unfold repairEta
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    linarith

theorem repair_intensity_cross (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    R016.gainFactor d / 6 ≤ repairEta d j * (1/6 - 1/(24*d)) := by
  have ha := repairHazard_bounds d j hd hj
  have hq := repairSurvival_bounds d j hd hj
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hqpos : 0 < 3 + repairSurvival d j := by linarith
  have hid : (3 + repairSurvival d j) *
      (repairEta d j * (1/6 - 1/(24*d)) - R016.gainFactor d / 6) =
      (1/d - repairHazard d j)/2 +
      (3 + repairSurvival d j)/(16*d*(d-2)) := by
    unfold repairEta repairSurvival R016.gainFactor
    have hdne := ne_of_gt hd0
    have hd2ne := ne_of_gt hd2
    have hqne : 3 + (1 - repairHazard d j) ≠ 0 := by
      change 3 + repairSurvival d j ≠ 0
      exact ne_of_gt hqpos
    field_simp
    ring
  have hright : 0 ≤ (1/d - repairHazard d j)/2 +
      (3 + repairSurvival d j)/(16*d*(d-2)) := by
    apply add_nonneg
    · linarith
    · exact div_nonneg hqpos.le (by positivity)
  rw [← hid] at hright
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hright hqpos)

theorem repair_comparator_ratio_endpoint (d j h : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    repairComparatorMean d j h / R016.redirectionMarginal d h ≤
      repairComparatorMean d j 1 / R016.endpointMarginal d := by
  have hg := R016.gain_lower_bound d hd
  have hp := repairMarginal_pos d 0 hd (by norm_num)
  have hcross := repair_intensity_cross d j hd hj
  have hb := affine_ratio_endpoint (1/6 - 1/(24*d)) (1/6)
    (R016.gainFactor d / 18) (repairEta d j / 18) h
    (by simpa [R016.redirectionMarginal] using hp) (by linarith) hh hh1 (by nlinarith)
  have he := R016.endpoint_identity d (by linarith) (by linarith)
  rw [← he]
  convert hb using 1 <;> unfold repairComparatorMean R016.redirectionMarginal <;> ring

theorem repair_cost_endpoint (d : ℝ) (j : ℕ) (h : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    repairNormalizedCost d j h ≤ repairNormalizedCost d j 1 := by
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have he := repair_eta_bounds d j hd hjr
  have he0 := he.1
  have hmean : 0 ≤ repairComparatorMean d j h := by unfold repairComparatorMean; positivity
  have hp := repairMarginal_pos d h hd hh
  have hratio := repair_comparator_ratio_endpoint d j h hd hjr hh hh1
  rw [← R016.endpoint_identity d (by linarith) (by linarith)] at hratio
  unfold repairNormalizedCost
  apply pow_le_pow_left₀ (by unfold repairSecondGate; positivity)
  apply mul_le_mul_of_nonneg_left _ (by unfold repairSecondGate; positivity)
  exact pow_le_pow_left₀ (div_nonneg hmean hp.le) hratio 2

end PoissonReserve.R019
