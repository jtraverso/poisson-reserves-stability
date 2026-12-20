module

public import PoissonReserve.RescueTimeBounds
public import PoissonReserve.RescueInfiniteTransfer


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem rescueRefinedTrigger_upper (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    rescueRefinedTrigger d j ≤ 1 / (d - 2) := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hq := repairSurvival_bounds d j hd hj
  have hL := R016.gain_lower_bound d hd
  have hL0 : 0 < R016.gainFactor d := by linarith
  have hsmall : 3 / (8 * (d - 2)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hid : d * R016.gainFactor d = d - 1 - 3 / (8 * (d - 2)) := by
    unfold R016.gainFactor
    have hdne := ne_of_gt hd0
    field_simp
  have hden : d - 2 ≤ d * R016.gainFactor d := by linarith
  unfold rescueRefinedTrigger
  apply (div_le_div_iff₀ (mul_pos hd0 hL0) hd2).mpr
  have hmul := mul_le_mul_of_nonneg_right hq.2 hd2.le
  nlinarith

theorem rescueCoarseTrigger_lower (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j)
    (hphys : 2 * j ≤ d + 1) :
    rescueRefinedTrigger d j ≤ rescueCoarseTrigger d j := by
  have hbar := rescueRefinedTrigger_upper d j hd hj
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hden : 0 < d - 2 * j + 2 := by linarith
  unfold rescueCoarseTrigger
  apply le_min
  · exact hbar.trans ((one_div_le_one_div hd2 hden).mpr (by linarith))
  · apply hbar.trans
    apply (div_le_div_iff₀ hd2 hd0).mpr
    linarith

theorem rescue_coarse_variance_endpoint (d j c t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    rescueCoarseVariance d j c t ≤ rescueCoarseVariance d j c 1 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hmul := mul_le_mul_of_nonneg_right ht2 (sq_nonneg c)
  unfold rescueCoarseVariance
  simp only [one_pow, one_mul]
  apply add_le_add (le_refl (1 : ℝ))
  apply div_le_div_of_nonneg_right
  · nlinarith
  · positivity

theorem rescue_coarse_intensity_endpoint (d j c t : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (hc : rescueRefinedTrigger d j ≤ c)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    rescueRowMean d j c t / rescuePathMarginal d t ≤
      rescueRowMean d j c 1 / rescuePathMarginal d 1 := by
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
      (c / 36) * R016.endpointMarginal d := by
    have hm := mul_le_mul_of_nonneg_left hcross (show 0 ≤ 1 / (36 * d) by positivity)
    have hweak : (rescueRefinedTrigger d j / 36) * R016.endpointMarginal d ≤
        (c / 36) * R016.endpointMarginal d := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact div_le_div_of_nonneg_right hc (by norm_num)
    apply le_trans _ hweak
    convert hm using 1
    unfold rescueRefinedTrigger
    field_simp
  have h := affine_ratio_endpoint (R016.endpointMarginal d) (rescueRowMean d j 0 0)
    (1 / (36 * d)) (c / 36) t (by linarith) (by positivity) ht ht1 hneed
  convert h using 1 <;> simp only [rescueRowMean, rescuePathMarginal] <;> ring

end PoissonReserve.R019
