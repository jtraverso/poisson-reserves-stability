module

public import PoissonReserve.RescueParameterBounds


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem rescue_refined_variance_endpoint (d j t : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    rescueRefinedVariance d j t ≤ rescueRefinedVariance d j 1 := by
  have ha := repairHazard_bounds d j hd hj
  have hc := rescueRefinedTrigger_bounds d j hd hj
  have hg := repairGateMean_bounds d j hd hj
  have h := variance_ratio_endpoint (repairHazard d j) (rescueRefinedTrigger d j)
    (repairGateMean d j) t (by linarith) (by linarith) ht ht1
    (variance_endpoint_gap _ _ _ ha.1.le (ha.2.1.trans ha.2.2)
      (ha.2.1.trans hc.1) hc.2 hg.1 hg.2)
  unfold rescueRefinedVariance rescueRefinedAlpha
  simp only [one_mul, one_pow]
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3 / 16)
  convert add_le_add_left hh 1 using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem rescue_refined_intensity_endpoint (d j t : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    rescueRowMean d j (rescueRefinedTrigger d j) t / rescuePathMarginal d t ≤
      rescueRowMean d j (rescueRefinedTrigger d j) 1 / rescuePathMarginal d 1 := by
  have ha := repairHazard_bounds d j hd hj
  have hq := repairSurvival_bounds d j hd hj
  have hp0 := R016.endpoint_uniform_lower d hd
  have hL := R016.gain_lower_bound d hd
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hL0 : 0 < R016.gainFactor d := by linarith
  have hid := rescue_intensity_cross_identity d j (ne_of_gt hd0) (ne_of_gt hd2)
  have hcross : rescueRowMean d j 0 0 ≤
      (repairSurvival d j * R016.endpointMarginal d) / R016.gainFactor d := by
    apply (le_div_iff₀ hL0).mpr
    have hx : 0 ≤ (1 / d - repairHazard d j) / 8 := by linarith
    have hq0 : 0 ≤ repairSurvival d j := by linarith
    have hy : 0 ≤ (3 + repairSurvival d j) / (64 * d * (d - 2)) := by positivity
    nlinarith
  have hneed : (1 / (36 * d)) * rescueRowMean d j 0 0 ≤
      (rescueRefinedTrigger d j / 36) * R016.endpointMarginal d := by
    have hm := mul_le_mul_of_nonneg_left hcross (show 0 ≤ 1 / (36 * d) by positivity)
    convert hm using 1
    unfold rescueRefinedTrigger
    field_simp
  have h := affine_ratio_endpoint (R016.endpointMarginal d) (rescueRowMean d j 0 0)
    (1 / (36 * d)) (rescueRefinedTrigger d j / 36) t (by linarith) (by positivity) ht ht1 hneed
  convert h using 1 <;> simp only [rescueRowMean, rescuePathMarginal] <;> ring

end PoissonReserve.R019
