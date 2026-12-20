module

public import PoissonReserve.RescueFiniteReal
public import PoissonReserve.RescueNormalizedCost
public import PoissonReserve.RescuePhysicalBudget


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem normalized_power_spending (K H b p D C : ℝ) (j : ℕ) (hp : 0 < p)
    (h : K ^ 2 * (H * b ^ 2) ^ j * D ^ 2 ≤ p ^ (2 * j) * C ^ 2) :
    K ^ 2 * (H * (b / p) ^ 2) ^ j * D ^ 2 ≤ C ^ 2 := by
  apply (mul_le_mul_iff_right₀ (pow_pos hp (2 * j))).mp
  calc
    p ^ (2 * j) * (K ^ 2 * (H * (b / p) ^ 2) ^ j * D ^ 2) =
        K ^ 2 * (H * b ^ 2) ^ j * D ^ 2 := by
      rw [div_pow, mul_pow, div_pow, ← pow_mul]
      field_simp
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ _ := h

theorem rescue_finite_path_spending (s d j : ℕ) (t : ℝ)
    (h : RescueFiniteDomain s d j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    rescueRefinedCost d j t * (rescueFiniteCoefficient s d j : ℝ) ^ 2 ≤
      degreeProfile (1 / (400 * (s : ℝ))) j ^ 2 := by
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast h.2.2.1
  have hj : 2 ≤ j := h.2.2.2.2.2.2.1
  have hjs : j ≤ 2 * s := h.2.2.2.2.2.2.2.1
  have hjd : j + 2 * s ≤ d + 1 := h.2.2.2.2.2.2.2.2
  have hphys : 2 * (j : ℝ) ≤ d + 1 := by exact_mod_cast (show 2 * j ≤ d + 1 by omega)
  have hmono := rescue_refined_cost_endpoint d j t hd hj ht ht1 hphys
  have hend := rescue_finite_endpoint_spending s d j h
  have hnorm := normalized_power_spending _ _ _ _ _ _ j
    (rescuePathMarginal_pos d 1 hd (by norm_num)) hend
  exact (mul_le_mul_of_nonneg_right hmono (sq_nonneg _)).trans hnorm

theorem rescue_infinite_endpoint_spending (s d : ℝ) (j : ℕ)
    (hs : 0 < s) (hd : 5 ≤ d) (hj : 2 ≤ j) (hjs : (j : ℝ) ≤ 2 * s)
    (hphys : 2 * (j : ℝ) ≤ d + 1)
    (hB : rescueCoarseBudget d ≤ 11 / (1200 * s)) :
    rescueCoarseCost d j 1 * degreeProfile (1 / (48 * s)) j ^ 2 ≤
      degreeProfile (1 / (400 * s)) j ^ 2 := by
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hcbar := rescueRefinedTrigger_bounds d j hd hjr
  have hc := rescueCoarseTrigger_lower d j hd hjr hphys
  have hd0 : 0 < d := by linarith
  have hc0 : 0 ≤ rescueCoarseTrigger d j :=
    (by positivity : (0 : ℝ) ≤ 1 / d).trans (hcbar.1.trans hc)
  have hbpos := rescueRowMean_pos d j (rescueCoarseTrigger d j) 1 hd hjr hc0 (by norm_num)
  have hHpos : 0 < rescueCoarseVariance d j (rescueCoarseTrigger d j) 1 := by
    unfold rescueCoarseVariance
    positivity
  have hIpos : 0 < rescueCoarseIntensitySquare d j (rescueCoarseTrigger d j) 1 :=
    mul_pos hHpos (sq_pos_of_pos hbpos)
  have hβ := rescue_infinite_loss_bound d j hd hjr hphys
  have hthreshold := R016.profile400_general_threshold s (ne_of_gt hs)
  have hbudget : 1 - (j : ℝ) * (1 / (48 * s) - 1 / (400 * s)) / 2 ≤
      rescuePathMarginal d 1 ^ 2 / rescueCoarseIntensitySquare d j (rescueCoarseTrigger d j) 1 := by
    have hmul := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) j)
    nlinarith
  have horder : 1 / (400 * s) ≤ 1 / (48 * s) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hphysical : (j : ℝ) * (1 / (48 * s)) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hspend := profile_squared_scale_transfer (1 / (48 * s)) (1 / (400 * s))
    (rescuePathMarginal d 1 ^ 2) (rescueCoarseIntensitySquare d j (rescueCoarseTrigger d j) 1)
    j hj (by positivity) horder hphysical hIpos hbudget
  have hnum : 1 ^ 2 * (rescueCoarseVariance d j (rescueCoarseTrigger d j) 1 *
        rescueRowMean d j (rescueCoarseTrigger d j) 1 ^ 2) ^ j * degreeProfile (1 / (48 * s)) j ^ 2 ≤
      rescuePathMarginal d 1 ^ (2 * j) * degreeProfile (1 / (400 * s)) j ^ 2 := by
    simpa [rescueCoarseIntensitySquare, ← pow_mul] using hspend
  have hn := normalized_power_spending _ _ _ _ _ _ j
    (rescuePathMarginal_pos d 1 hd (by norm_num)) hnum
  simpa [rescueCoarseCost] using hn

theorem rescue_infinite_path_spending (s d : ℝ) (j : ℕ) (t : ℝ)
    (hs : 0 < s) (hd : 5 ≤ d) (hj : 2 ≤ j) (hjs : (j : ℝ) ≤ 2 * s)
    (hphys : 2 * (j : ℝ) ≤ d + 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hB : rescueCoarseBudget d ≤ 11 / (1200 * s)) :
    rescueCoarseCost d j t * degreeProfile (1 / (48 * s)) j ^ 2 ≤
      degreeProfile (1 / (400 * s)) j ^ 2 := by
  exact (mul_le_mul_of_nonneg_right
    (rescue_coarse_cost_endpoint d j t hd hj ht ht1 hphys) (sq_nonneg _)).trans
      (rescue_infinite_endpoint_spending s d j hs hd hj hjs hphys hB)

end PoissonReserve.R019
