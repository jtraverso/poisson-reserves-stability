module

public import PoissonReserve.RescueCoarsePath
public import PoissonReserve.RescueBankInflation


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem rescueRowMean_pos (d j c t : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j)
    (hc : 0 ≤ c) (ht : 0 ≤ t) : 0 < rescueRowMean d j c t := by
  have ha := repairHazard_bounds d j hd hj
  unfold rescueRowMean
  nlinarith [mul_nonneg hc ht]

theorem rescueBankInflation_nonneg (d q t : ℝ) (j : ℕ)
    (hd : 0 < d) (hq : 0 ≤ q) (ht : 0 ≤ t) (hphys : 2 * (j : ℝ) ≤ d + 1) :
    0 ≤ rescueBankInflation d q t j := by
  unfold rescueBankInflation
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro r hr
    have hrj : r ≤ j := by simpa using Finset.mem_range.mp hr
    exact div_nonneg (by positivity) (bankDenominator_physical_pos d j r hd hphys hrj).le
  · positivity

def rescueRefinedCost (d : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  rescueBankInflation d (repairSurvival d j) t j ^ 2 *
    (rescueRefinedVariance d j t *
      (rescueRowMean d j (rescueRefinedTrigger d j) t / rescuePathMarginal d t) ^ 2) ^ j

def rescueCoarseCost (d : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (rescueCoarseVariance d j (rescueCoarseTrigger d j) t *
    (rescueRowMean d j (rescueCoarseTrigger d j) t / rescuePathMarginal d t) ^ 2) ^ j

theorem rescue_refined_cost_endpoint (d : ℝ) (j : ℕ) (t : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hphys : 2 * (j : ℝ) ≤ d + 1) : rescueRefinedCost d j t ≤ rescueRefinedCost d j 1 := by
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd0 : 0 < d := by linarith
  have hq := repairSurvival_bounds d j hd hjr
  have hc := rescueRefinedTrigger_bounds d j hd hjr
  have hc0 : 0 ≤ rescueRefinedTrigger d j := by
    have hi : 0 ≤ 1 / d := by positivity
    exact hi.trans hc.1
  have hK := rescueBankInflation_endpoint d (repairSurvival d j) t j hd0 (by linarith) ht ht1 hphys
  have hK0 := rescueBankInflation_nonneg d (repairSurvival d j) t j hd0 (by linarith) ht hphys
  have hH := rescue_refined_variance_endpoint d j t hd hjr ht ht1
  have hH0 : 0 ≤ rescueRefinedVariance d j t := by unfold rescueRefinedVariance; positivity
  have hb := rescue_refined_intensity_endpoint d j t hd hjr ht ht1
  have hb0 : 0 ≤ rescueRowMean d j (rescueRefinedTrigger d j) t / rescuePathMarginal d t :=
    div_nonneg (rescueRowMean_pos d j _ t hd hjr hc0 ht).le (rescuePathMarginal_pos d t hd ht).le
  unfold rescueRefinedCost
  apply mul_le_mul (pow_le_pow_left₀ hK0 hK 2)
  · apply pow_le_pow_left₀ (mul_nonneg hH0 (sq_nonneg _))
    exact mul_le_mul hH (pow_le_pow_left₀ hb0 hb 2) (sq_nonneg _) (hH0.trans hH)
  · positivity
  · positivity

theorem rescue_coarse_cost_endpoint (d : ℝ) (j : ℕ) (t : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hphys : 2 * (j : ℝ) ≤ d + 1) : rescueCoarseCost d j t ≤ rescueCoarseCost d j 1 := by
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hc := rescueCoarseTrigger_lower d j hd hjr hphys
  have hcbar := rescueRefinedTrigger_bounds d j hd hjr
  have hd0 : 0 < d := by linarith
  have hc0 : 0 ≤ rescueCoarseTrigger d j := by
    have hi : 0 ≤ 1 / d := by positivity
    exact hi.trans (hcbar.1.trans hc)
  have hH := rescue_coarse_variance_endpoint d j (rescueCoarseTrigger d j) t ht ht1
  have hH0 : 0 ≤ rescueCoarseVariance d j (rescueCoarseTrigger d j) t := by
    unfold rescueCoarseVariance
    positivity
  have hb := rescue_coarse_intensity_endpoint d j (rescueCoarseTrigger d j) t hd hjr hc ht ht1
  have hb0 : 0 ≤ rescueRowMean d j (rescueCoarseTrigger d j) t / rescuePathMarginal d t :=
    div_nonneg (rescueRowMean_pos d j _ t hd hjr hc0 ht).le (rescuePathMarginal_pos d t hd ht).le
  unfold rescueCoarseCost
  apply pow_le_pow_left₀ (mul_nonneg hH0 (sq_nonneg _))
  exact mul_le_mul hH (pow_le_pow_left₀ hb0 hb 2) (sq_nonneg _) (hH0.trans hH)

end PoissonReserve.R019
