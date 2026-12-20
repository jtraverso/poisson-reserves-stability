module

public import PoissonReserve.OptimizationRescueFiniteCoverage


@[expose] public section

noncomputable section
namespace PoissonReserve.R020
open R019

@[simp] theorem rescueRatCoarseTrigger_cast (d j : ℕ) :
    (rescueRatCoarseTrigger d j : ℝ)=rescueCoarseTrigger d j := by
  simp [rescueRatCoarseTrigger,rescueCoarseTrigger]

@[simp] theorem rescueRatCoarseVariance_cast (d j : ℕ) :
    (rescueRatCoarseVariance d j : ℝ)=rescueCoarseVariance d j (rescueCoarseTrigger d j) 1 := by
  simp [rescueRatCoarseVariance,rescueCoarseVariance]

@[simp] theorem rescueRatCoarseMean_cast (d j : ℕ) :
    (rescueRatCoarseMean d j : ℝ)=rescueRowMean d j (rescueCoarseTrigger d j) 1 := by
  simp [rescueRatCoarseMean,rescueRowMean]

theorem rescue_optimized_refined_endpoint (s d j : ℕ) (h : RescueFiniteDomain s d j) :
    rescueBankInflation d (repairSurvival d j) 1 j ^ 2 *
      (rescueRefinedVariance d j 1 * rescueRowMean d j (rescueRefinedTrigger d j) 1 ^ 2) ^ j *
      (rescueFiniteCoefficient s d j : ℝ) ^ 2 ≤
    rescuePathMarginal d 1 ^ (2*j) * degreeProfile (1/(91*(s : ℝ))) j ^ 2 := by
  have hc:=rescue_optimized_refined_check s d j h
  unfold rescueOptimizedRefinedCheck at hc
  have hr : ((rescueRatBank d j ^ 2 * (rescueRatVariance d j * rescueRatMean d j ^ 2) ^ j *
      rescueFiniteCoefficient s d j ^ 2 : ℚ) : ℝ) ≤
      ((rescueRatMarginal d ^ (2*j) * rescueRatProfile (1/(91*s : ℚ)) j ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast hc
  simpa using hr

theorem rescue_optimized_refined_spending (s d j : ℕ) (t : ℝ)
    (h : RescueFiniteDomain s d j) (ht : 0≤t) (ht1 : t≤1) :
    rescueRefinedCost d j t * (rescueFiniteCoefficient s d j : ℝ)^2≤
      degreeProfile (1/(91*(s : ℝ))) j ^ 2 := by
  have hd : (5:ℝ)≤d := by exact_mod_cast h.2.2.1
  have hj : 2≤j := h.2.2.2.2.2.2.1
  have hjs : j≤2*s := h.2.2.2.2.2.2.2.1
  have hjd : j+2*s≤d+1 := h.2.2.2.2.2.2.2.2
  have hphys : 2*(j : ℝ)≤d+1 := by exact_mod_cast (show 2*j≤d+1 by omega)
  have hmono:=rescue_refined_cost_endpoint d j t hd hj ht ht1 hphys
  have hend:=rescue_optimized_refined_endpoint s d j h
  have hnorm:=normalized_power_spending _ _ _ _ _ _ j
    (rescuePathMarginal_pos d 1 hd (by norm_num)) hend
  exact (mul_le_mul_of_nonneg_right hmono (sq_nonneg _)).trans hnorm

theorem rescue_optimized_bridge_endpoint (s d j : ℕ)
    (h : RescueOptimizedBridgeDomain s d j) :
    (rescueCoarseVariance d j (rescueCoarseTrigger d j) 1 *
      rescueRowMean d j (rescueCoarseTrigger d j) 1 ^ 2)^j *
      degreeProfile (1/(48*(s : ℝ))) j ^ 2 ≤
    rescuePathMarginal d 1 ^ (2*j) * degreeProfile (1/(91*(s : ℝ))) j ^ 2 := by
  have hc:=rescue_optimized_bridge_check s d j h
  unfold rescueOptimizedBridgeCheck at hc
  have hr : (((rescueRatCoarseVariance d j * rescueRatCoarseMean d j ^ 2)^j *
      rescueRatProfile (1/(48*s : ℚ)) j ^ 2 : ℚ) : ℝ) ≤
      ((rescueRatMarginal d ^ (2*j) * rescueRatProfile (1/(91*s : ℚ)) j ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast hc
  simpa using hr

theorem rescue_optimized_bridge_spending (s d j : ℕ) (t : ℝ)
    (h : RescueOptimizedBridgeDomain s d j) (ht : 0≤t) (ht1 : t≤1) :
    rescueCoarseCost d j t * degreeProfile (1/(48*(s : ℝ))) j ^ 2≤
      degreeProfile (1/(91*(s : ℝ))) j ^ 2 := by
  have hd : (5:ℝ)≤d := by exact_mod_cast h.1.2.1
  have hj : 2≤j := h.1.2.2.2.2.1
  have hjs : j≤2*s := h.1.2.2.2.2.2.1
  have hjd : j+2*s≤d+1 := h.1.2.2.2.2.2.2
  have hphys : 2*(j : ℝ)≤d+1 := by exact_mod_cast (show 2*j≤d+1 by omega)
  have hmono:=rescue_coarse_cost_endpoint d j t hd hj ht ht1 hphys
  have hend:=rescue_optimized_bridge_endpoint s d j h
  have hnorm:=normalized_power_spending 1 _ _ _ _ _ j
    (rescuePathMarginal_pos d 1 hd (by norm_num)) (by simpa using hend)
  have hnorm' : rescueCoarseCost d j 1 * degreeProfile (1/(48*(s : ℝ))) j ^ 2≤
      degreeProfile (1/(91*(s : ℝ))) j ^ 2 := by simpa [rescueCoarseCost] using hnorm
  exact (mul_le_mul_of_nonneg_right hmono (sq_nonneg _)).trans hnorm'

end PoissonReserve.R020
