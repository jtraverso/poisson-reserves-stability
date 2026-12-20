module

public import PoissonReserve.Paper1.GateBankBound
public import PoissonReserve.RescueNormalizedCost
public import PoissonReserve.RescueTimeBounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Degree-sensitive bank charge (P2, section 3 of R030)

`K_j^* (H b / p)^j ≤ (1 - A'_d)^{-j}` with
`A'_d = (197/528)/d² + ((115/72)(j-1) + 10/9)/d³`, at every rescue time.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open R019

/-- The degree-sensitive loss `A'_d` of R030. -/
def bankLoss (d : ℝ) (j : ℕ) : ℝ :=
  197 / 528 / d ^ 2 + (115 / 72 * (j - 1) + 10 / 9) / d ^ 3

/-- Normalized price of the transfer from the marked rescue law to the auxiliary law. -/
def gateAwareCost (d : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  gateBankFactor d (repairSurvival d j) (t / d) j *
    (Real.sqrt (rescueRefinedVariance d j t) *
      (rescueRowMean d j (rescueRefinedTrigger d j) t / rescuePathMarginal d t)) ^ j

theorem bankLoss_bounds (d : ℝ) (j : ℕ) (hd : 13 ≤ d) (hj : 2 ≤ j) (hphys : 2 * (j : ℝ) ≤ d + 1) :
    0 < bankLoss d j ∧ bankLoss d j ≤ 1 / 100 := by
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd0 : 0 < d := by linarith
  have h1 : 0 < (j : ℝ) - 1 := by linarith
  refine ⟨by unfold bankLoss; positivity, ?_⟩
  unfold bankLoss
  have e : 197 / 528 / d ^ 2 + (115 / 72 * ((j : ℝ) - 1) + 10 / 9) / d ^ 3 =
      (197 / 528 * d + (115 / 72 * (j - 1) + 10 / 9)) / d ^ 3 := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h2 : 169 * d ≤ d ^ 3 := by nlinarith [mul_nonneg hd0.le (mul_nonneg (sub_nonneg.2 hd) (by linarith : 0 ≤ d + 13))]
  nlinarith

theorem hazard_gap (d : ℝ) (j : ℕ) (hd : 13 ≤ d) (hj : 2 ≤ j) :
    1 / d - repairHazard d j ≤ 13 / 5 * (j - 1) / d ^ 3 := by
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd0 : 0 < d := by linarith
  have hA : 0 < rescueTransferA d j := by unfold rescueTransferA; nlinarith
  have e : 1 / d - repairHazard d j = 2 * (j - 1) / (d * rescueTransferA d j) := by
    unfold repairHazard
    have := hA.ne'
    field_simp
    unfold rescueTransferA
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (j : ℝ) - 1 := by linarith
  have h2 : 10 * d ^ 2 ≤ 13 * rescueTransferA d j := by unfold rescueTransferA; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h1 hd0.le)
  nlinarith

theorem hazard_gap_coarse (d : ℝ) (j : ℕ) (hd : 13 ≤ d) (hj : 2 ≤ j) (hphys : 2 * (j : ℝ) ≤ d + 1) :
    1 / d - repairHazard d j ≤ 6 / 5 / d ^ 2 := by
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd0 : 0 < d := by linarith
  have hA : 0 < rescueTransferA d j := by unfold rescueTransferA; nlinarith
  have e : 1 / d - repairHazard d j = 2 * (j - 1) / (d * rescueTransferA d j) := by
    unfold repairHazard
    have := hA.ne'
    field_simp
    unfold rescueTransferA
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 2 * ((j : ℝ) - 1) * d ≤ 6 / 5 * rescueTransferA d j := by
    unfold rescueTransferA; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hd0.le]

theorem gainFactor_lower (d : ℝ) (hd : 13 ≤ d) : d - 2 ≤ d * R016.gainFactor d := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have e : d * R016.gainFactor d = d - 1 - 3 / (8 * (d - 2)) := by
    unfold R016.gainFactor
    have := hd2.ne'
    field_simp
  rw [e]
  have : 3 / (8 * (d - 2)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  linarith

theorem trigger_upper (d : ℝ) (j : ℕ) (hd : 13 ≤ d) (hj : 2 ≤ j) :
    rescueRefinedTrigger d j ≤ 1 / (d - 2) := by
  have hq := repairSurvival_bounds d j (by linarith) (by exact_mod_cast hj)
  have hL := gainFactor_lower d hd
  unfold rescueRefinedTrigger
  exact div_le_div₀ (by norm_num) hq.2 (by linarith) hL

theorem trigger_gap (d : ℝ) (j : ℕ) (hd : 13 ≤ d) (hj : 2 ≤ j) (hphys : 2 * (j : ℝ) ≤ d + 1) :
    rescueRefinedTrigger d j - 1 / d ≤ 2 / d ^ 3 := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hL := gainFactor_lower d hd
  have hDL : 0 < d * R016.gainFactor d := by linarith
  have g1 := hazard_gap_coarse d j hd hj hphys
  have g2 : 3 / (8 * d * (d - 2)) ≤ 39 / 88 / d ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e : rescueRefinedTrigger d j - 1 / d =
      ((1 / d - repairHazard d j) + 3 / (8 * d * (d - 2))) / (d * R016.gainFactor d) := by
    have hLne : R016.gainFactor d ≠ 0 := fun h => by rw [h, mul_zero] at hDL; exact lt_irrefl _ hDL
    unfold rescueRefinedTrigger
    rw [div_sub_div _ _ hDL.ne' hd0.ne', div_eq_div_iff (by positivity) hDL.ne']
    have hG : R016.gainFactor d = 1 - 1 / d - 3 / (8 * d * (d - 2)) := rfl
    have hS : repairSurvival d j = 1 - repairHazard d j := rfl
    have : (1 / d - repairHazard d j) + 3 / (8 * d * (d - 2)) = repairSurvival d j - R016.gainFactor d := by
      rw [hG, hS]; ring
    rw [this]; ring
  rw [e, div_le_div_iff₀ hDL (by positivity)]
  have hsum : (1 / d - repairHazard d j) + 3 / (8 * d * (d - 2)) ≤ (6 / 5 + 39 / 88) / d ^ 2 := by
    rw [add_div]; linarith
  have h1 := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ d ^ 3)
  have e2 : (6 / 5 + 39 / 88) / d ^ 2 * d ^ 3 = (6 / 5 + 39 / 88) * d := by field_simp
  rw [e2] at h1
  nlinarith

/-- Intensity ratio at rescue time one. -/
theorem intensity_ratio_bound (d : ℝ) (j : ℕ) (hd : 13 ≤ d) (hj : 2 ≤ j)
    (hphys : 2 * (j : ℝ) ≤ d + 1) :
    rescueRowMean d j (rescueRefinedTrigger d j) 1 / rescuePathMarginal d 1 ≤
      1 + (65 / 528 / d ^ 2 + (91 / 72 * (j - 1) + 5 / 18) / d ^ 3) := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 1 / 5 ≤ rescuePathMarginal d 1 := by
    have h := R016.endpoint_uniform_lower d (by linarith)
    have hi : 0 < 1 / (36 * d) := by positivity
    unfold rescuePathMarginal; linarith
  have g1 := hazard_gap d j hd hj
  have g2 := trigger_gap d j hd hj hphys
  have g3 : 1 / (48 * d * (d - 2)) ≤ 13 / 528 / d ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e : rescueRowMean d j (rescueRefinedTrigger d j) 1 - rescuePathMarginal d 1 =
      7 / 72 * (1 / d - repairHazard d j) + (rescueRefinedTrigger d j - 1 / d) / 36 +
        1 / (48 * d * (d - 2)) := by
    unfold rescueRowMean rescuePathMarginal R016.endpointMarginal
    have := hd2.ne'
    field_simp
    ring
  set V := 65 / 528 / d ^ 2 + (91 / 72 * ((j : ℝ) - 1) + 5 / 18) / d ^ 3 with hV
  have hV0 : 0 ≤ V := by
    have : 0 ≤ (j : ℝ) - 1 := by linarith
    positivity
  have hdiff : rescueRowMean d j (rescueRefinedTrigger d j) 1 - rescuePathMarginal d 1 ≤ V / 5 := by
    rw [e]
    have e2 : V / 5 = 7 / 72 * (13 / 5 * ((j : ℝ) - 1) / d ^ 3) + 2 / d ^ 3 / 36 + 13 / 528 / d ^ 2 := by
      rw [hV]; ring
    rw [e2]; linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hp hV0]

theorem variance_bound (d : ℝ) (j : ℕ) (hd : 13 ≤ d) (hj : 2 ≤ j) :
    Real.sqrt (rescueRefinedVariance d j 1) ≤ 1 + 1 / 4 / d ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have ha := repairHazard_bounds d j (by linarith) hJ
  have hc := rescueRefinedTrigger_bounds d j (by linarith) hJ
  have hc2 := trigger_upper d j hd hj
  have hi : 0 < 1 / d := by positivity
  have hα : 1 ≤ rescueRefinedAlpha d j 1 := by
    unfold rescueRefinedAlpha repairGateMean repairSurvival; linarith
  have hc3 : rescueRefinedTrigger d j ≤ 13 / 11 / d := by
    refine hc2.trans ?_
    rw [div_le_div_iff₀ (by linarith) hd0]; linarith
  have s1 : repairHazard d j ^ 2 ≤ (1 / d) ^ 2 := pow_le_pow_left₀ ha.1.le ha.2.1 2
  have s2 : rescueRefinedTrigger d j ^ 2 ≤ (13 / 11 / d) ^ 2 :=
    pow_le_pow_left₀ (hi.le.trans hc.1) hc3 2
  have hα2 : 1 ≤ rescueRefinedAlpha d j 1 ^ 2 := by nlinarith
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have hv : rescueRefinedVariance d j 1 ≤ 1 + 1 / 2 / d ^ 2 := by
    unfold rescueRefinedVariance
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ (by positivity)]
    have e1 : (1 / d) ^ 2 = 1 / d ^ 2 := by field_simp
    have e2 : (13 / 11 / d) ^ 2 = 169 / 121 * (1 / d ^ 2) := by field_simp; norm_num
    have e3 : 1 / 2 / d ^ 2 = 1 / 2 * (1 / d ^ 2) := by field_simp
    rw [e1] at s1; rw [e2] at s2; rw [e3]
    have hz : 0 < 1 / d ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hα2 hz.le
    nlinarith
  have : (1 + 1 / 4 / d ^ 2) ^ 2 = 1 + 1 / 2 / d ^ 2 + (1 / 4 / d ^ 2) ^ 2 := by ring
  rw [this]
  linarith [sq_nonneg (1 / 4 / d ^ 2)]

/-- **R030 bank charge**, for every rescue time in `[0,1]`. -/
theorem gateAwareCost_bound (d : ℝ) (j : ℕ) (t : ℝ) (hd : 13 ≤ d) (hj : 2 ≤ j)
    (hphys : 2 * (j : ℝ) ≤ d + 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    gateAwareCost d j t ≤ ((1 - bankLoss d j) ^ j)⁻¹ := by
  have hd0 : 0 < d := by linarith
  have hd5 : 5 ≤ d := by linarith
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hq : 1 - 1 / d ≤ repairSurvival d j := by
    have := (repairHazard_bounds d j hd5 hJ).2.1
    unfold repairSurvival; linarith
  have hK := gateBankFactor_bound d (repairSurvival d j) (t / d) j hd hj hphys hq
    (div_nonneg ht hd0.le) (div_le_div_of_nonneg_right ht1 hd0.le)
  have hc0 : 0 ≤ rescueRefinedTrigger d j :=
    (by positivity : 0 ≤ 1 / d).trans (rescueRefinedTrigger_bounds d j hd5 hJ).1
  have hH := (Real.sqrt_le_sqrt (rescue_refined_variance_endpoint d j t hd5 hJ ht ht1)).trans
    (variance_bound d j hd hj)
  have hb := (rescue_refined_intensity_endpoint d j t hd5 hJ ht ht1).trans
    (intensity_ratio_bound d j hd hj hphys)
  have hb0 : 0 ≤ rescueRowMean d j (rescueRefinedTrigger d j) t / rescuePathMarginal d t :=
    div_nonneg (rescueRowMean_pos d j _ t hd5 hJ hc0 ht).le (rescuePathMarginal_pos d t hd5 ht).le
  have hn : 0 ≤ (j : ℝ) - 1 := by linarith
  set w := (((j : ℝ) - 1) / 3 + 5 / 6) / d ^ 3 with hw
  set h := 1 / 4 / d ^ 2 with hh
  set v := 65 / 528 / d ^ 2 + (91 / 72 * ((j : ℝ) - 1) + 5 / 18) / d ^ 3 with hv
  have hw0 : 0 ≤ w := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hsum : w + (h + v) = bankLoss d j := by rw [hw, hh, hv]; unfold bankLoss; ring
  have hA := bankLoss_bounds d j hd hj hphys
  have hbern : 1 + j * w ≤ (1 + w) ^ j := one_add_mul_le_pow (by linarith) j
  have hprod : (1 + w) * ((1 + h) * (1 + v)) * (1 - bankLoss d j) ≤ 1 := by
    have e1 : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
    have e2 : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
    have e3 : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have e4 : 1 - bankLoss d j ≤ Real.exp (-(bankLoss d j)) := by
      linarith [Real.add_one_le_exp (-(bankLoss d j))]
    have hm : (1 + w) * ((1 + h) * (1 + v)) ≤ Real.exp w * (Real.exp h * Real.exp v) := by gcongr
    calc _ ≤ Real.exp w * (Real.exp h * Real.exp v) * Real.exp (-(bankLoss d j)) :=
          mul_le_mul hm e4 (by linarith) (by positivity)
      _ = 1 := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hsum, add_neg_cancel, Real.exp_zero]
  unfold gateAwareCost
  have hpow : (Real.sqrt (rescueRefinedVariance d j t) *
      (rescueRowMean d j (rescueRefinedTrigger d j) t / rescuePathMarginal d t)) ^ j ≤
      ((1 + h) * (1 + v)) ^ j :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hb0)
      (mul_le_mul hH hb hb0 (by linarith)) j
  have hpos : 0 < (1 - bankLoss d j) ^ j := pow_pos (by linarith) j
  rw [← one_div, le_div_iff₀ hpos]
  calc _ ≤ (1 + w) ^ j * ((1 + h) * (1 + v)) ^ j * (1 - bankLoss d j) ^ j := by
        refine mul_le_mul_of_nonneg_right ?_ hpos.le
        exact mul_le_mul (hK.trans hbern) hpow
          (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb0) j) (by positivity)
    _ = ((1 + w) * ((1 + h) * (1 + v)) * (1 - bankLoss d j)) ^ j := by
        rw [← mul_pow, ← mul_pow]
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) hprod

end PoissonReserve.Paper1
