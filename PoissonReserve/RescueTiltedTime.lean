module

public import PoissonReserve.RescueCoarsePath
public import PoissonReserve.RescueFiniteReal


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem tilted_time_interval (q g c t : ℝ) (hq : 0 < q) (hg : 0 < g)
    (hqg : q ≤ g) (hc : 0 ≤ c) (hcq : c ≤ 4*q) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (q-t*c/4)/(g+t*c/4) ∧ (q-t*c/4)/(g+t*c/4) ≤ q/g ∧ q/g ≤ 1 := by
  have hprod : t*c ≤ c := mul_le_of_le_one_left hc ht1
  have hden : 0 < g+t*c/4 := by positivity
  refine ⟨div_nonneg (by linarith) hden.le, ?_, (div_le_one hg).mpr hqg⟩
  apply (div_le_div_iff₀ hden hg).mpr
  have hz := mul_nonneg (mul_nonneg ht hc) (add_nonneg hg.le hq.le)
  nlinarith

theorem rescue_refined_time_interval (d j t : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rescueRefinedTime d j t ∧
    rescueRefinedTime d j t ≤ repairSurvival d j / repairGateMean d j ∧
    repairSurvival d j / repairGateMean d j ≤ 1 := by
  have hq := repairSurvival_bounds d j hd hj
  have hg := repairGateMean_bounds d j hd hj
  have hc := rescueRefinedTrigger_bounds d j hd hj
  have hd0 : 0 < d := by linarith
  have hc0 : 0 ≤ rescueRefinedTrigger d j := (by positivity : (0 : ℝ) ≤ 1/d).trans hc.1
  have hqg : repairSurvival d j ≤ repairGateMean d j := by unfold repairGateMean; linarith
  exact tilted_time_interval _ _ _ _ (by linarith) (by linarith) hqg hc0 (by linarith) ht ht1

def rescueCoarseAlpha (d j t : ℝ) : ℝ := repairGateMean d j + t*rescueCoarseTrigger d j/4
def rescueCoarseTime (d j t : ℝ) : ℝ :=
  (repairSurvival d j - t*rescueCoarseTrigger d j/4)/rescueCoarseAlpha d j t

theorem rescue_coarse_time_interval (d j t : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (hphys : 2*j ≤ d+1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rescueCoarseTime d j t ∧ rescueCoarseTime d j t ≤ 1 := by
  have hq := repairSurvival_bounds d j hd hj
  have hg := repairGateMean_bounds d j hd hj
  have hbar := rescueRefinedTrigger_bounds d j hd hj
  have hc := rescueCoarseTrigger_lower d j hd hj hphys
  have hd0 : 0 < d := by linarith
  have hc0 : 0 ≤ rescueCoarseTrigger d j := (by positivity : (0 : ℝ) ≤ 1/d).trans (hbar.1.trans hc)
  have hc1 : rescueCoarseTrigger d j ≤ 3/5 := by
    have hmin : rescueCoarseTrigger d j ≤ 3/d := min_le_right _ _
    apply hmin.trans
    exact (div_le_iff₀ hd0).mpr (by linarith)
  have hqg : repairSurvival d j ≤ repairGateMean d j := by unfold repairGateMean; linarith
  have hi := tilted_time_interval _ _ _ _ (by linarith) (by linarith) hqg hc0 (by linarith) ht ht1
  exact ⟨hi.1, hi.2.1.trans hi.2.2⟩

theorem rescue_refined_time_le_finite (d j : ℕ) (t : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    rescueRefinedTime d j t ≤ (rescueRatTime d j : ℝ) := by
  have h := (rescue_refined_time_interval d j t (by exact_mod_cast hd) (by exact_mod_cast hj) ht ht1).2.1
  simpa only [rescueRatTime, Rat.cast_div, rescueRatSurvival_cast, rescueRatGate_cast] using h

end PoissonReserve.R019
