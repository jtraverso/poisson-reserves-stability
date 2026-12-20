module

public import PoissonReserve.RepairTimeBounds
public import PoissonReserve.RescueSelectedBaseProfiles
public import PoissonReserve.RescueNormalizedCost


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R020
open R019

/-- At zero rescue time the exact bank inflation is one, in every degree. -/
theorem rescueBankInflation_zero (d q : ℝ) (j : ℕ) (hq : q≠0) :
    rescueBankInflation d q 0 j=1 := by
  unfold rescueBankInflation
  rw [Finset.sum_eq_single 0]
  · simp [bankDenominator,pow_ne_zero j hq]
  · intro r hr hr0
    simp [zero_pow hr0]
  · simp

/-- The auxiliary time at the redirection endpoint is the zero-rescue time. -/
theorem repairEta_eq_rescue_time_zero (d j : ℝ) :
    repairEta d j=rescueRefinedTime d j 0 := by
  simp only [rescueRefinedTime,rescueRefinedAlpha,zero_mul,zero_div,sub_zero,add_zero,
    repairEta,repairGateMean,div_div_eq_mul_div]
  ring

theorem repairEta_eq_rat_time (d : ℕ) (j : ℕ) :
    repairEta d j=(rescueRatTime d j : ℝ) := by
  simp only [rescueRatTime,Rat.cast_div,rescueRatSurvival_cast,rescueRatGate_cast,
    repairEta,repairGateMean,div_div_eq_mul_div]
  ring

/-- The endpoint second-moment cost agrees exactly with the coarse rescue cost
at zero rescue time. No comparison of different probability laws is assumed. -/
theorem repair_endpoint_cost_eq_coarse_zero (d : ℝ) (j : ℕ)
    (hd : 5≤d) (hj : 2≤j) :
    repairNormalizedCost d j 1=rescueCoarseCost d j 0 := by
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hq := repairSurvival_bounds d j hd hjR
  have hg : 3+repairSurvival d j≠0 := by linarith
  have hp : R016.endpointMarginal d≠0 := by
    have hh := R016.endpoint_uniform_lower d hd
    linarith
  unfold repairNormalizedCost rescueCoarseCost
  rw [R016.endpoint_identity d (by linarith) (by linarith)]
  congr 1
  simp only [rescueCoarseVariance,rescueRowMean,rescuePathMarginal,zero_mul,zero_div,add_zero,repairSecondGate,repairComparatorMean,repairEta,
    repairGateMean,mul_one]
  unfold repairSurvival at hg ⊢
  field_simp [hg,hp]
  ring

theorem repair_endpoint_cost_eq_refined_zero (d : ℝ) (j : ℕ)
    (hd : 5≤d) (hj : 2≤j) :
    repairNormalizedCost d j 1=rescueRefinedCost d j 0 := by
  rw [repair_endpoint_cost_eq_coarse_zero d j hd hj]
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hq := repairSurvival_bounds d j hd hjR
  unfold rescueRefinedCost rescueCoarseCost
  rw [rescueBankInflation_zero d (repairSurvival d j) j (by linarith)]
  simp only [one_pow,one_mul,rescueRefinedVariance,rescueCoarseVariance,
    rescueRefinedAlpha,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,zero_div,add_zero,
    rescueRowMean]

theorem repair_cost_le_refined_zero (d : ℝ) (j : ℕ) (h : ℝ)
    (hd : 5≤d) (hj : 2≤j) (h0 : 0≤h) (h1 : h≤1) :
    repairNormalizedCost d j h≤rescueRefinedCost d j 0 := by
  rw [←repair_endpoint_cost_eq_refined_zero d j hd hj]
  exact repair_cost_endpoint d j h hd hj h0 h1

theorem repair_cost_le_coarse_zero (d : ℝ) (j : ℕ) (h : ℝ)
    (hd : 5≤d) (hj : 2≤j) (h0 : 0≤h) (h1 : h≤1) :
    repairNormalizedCost d j h≤rescueCoarseCost d j 0 := by
  rw [←repair_endpoint_cost_eq_coarse_zero d j hd hj]
  exact repair_cost_endpoint d j h hd hj h0 h1

end PoissonReserve.R020
