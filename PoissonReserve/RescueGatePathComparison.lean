module

public import PoissonReserve.RescueGateComparison
public import PoissonReserve.RescueTiltedTime
public import PoissonReserve.MarkedRescueLaw


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem repairGateMean_decomposition (d j : ℝ) :
    repairGateMean d j=repairSurvival d j+3*repairHazard d j/4 := by
  unfold repairGateMean repairSurvival
  ring

theorem rescuePrivateClock_product (d j t : ℝ) :
    repairSurvival d j*rescuePrivateClock d t =
      repairSurvival d j/3+t*rescueRefinedTrigger d j/6 := by
  unfold rescuePrivateClock rescueRefinedTrigger
  ring

theorem refined_gateInflation (d j t : ℝ) :
    gateInflation (rescueRefinedAlpha d j t) (repairHazard d j) (t*rescueRefinedTrigger d j) =
      Real.sqrt (rescueRefinedVariance d j t) := by
  unfold gateInflation gateVarianceCap rescueRefinedVariance
  congr 1
  ring

theorem coarse_gateInflation (d j t : ℝ) :
    gateInflation (repairGateMean d j) (repairHazard d j) (t*rescueCoarseTrigger d j) =
      Real.sqrt (rescueCoarseVariance d j (rescueCoarseTrigger d j) t) := by
  unfold gateInflation gateVarianceCap rescueCoarseVariance
  congr 1
  ring

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- The refined gate comparator at the actual rescue clock and bank parameters. -/
theorem rescue_gate_refined_path (net : RedirectionIncidence E B) (d j t : ℝ)
    (hd : 5≤d) (hj : 2≤j) (ht : 0≤t) (ht1 : t≤1) :
    rescueGateAverage net (repairSurvival d j) (repairHazard d j)
      (t*rescueRefinedTrigger d j) (rescuePrivateClock d t) ≤
      (Real.sqrt (rescueRefinedVariance d j t)*rescueRefinedAlpha d j t)^Fintype.card E *
        redirectionInclusion net (rescueRefinedTime d j t) Finset.univ := by
  have hq := repairSurvival_bounds d j hd hj
  have ha := repairHazard_bounds d j hd hj
  have hc := rescueRefinedTrigger_bounds d j hd hj
  have hg := repairGateMean_bounds d j hd hj
  have hc0 : 0≤rescueRefinedTrigger d j := (by positivity : 0≤1/d).trans hc.1
  have htc : t*rescueRefinedTrigger d j≤1 := by nlinarith [mul_nonneg ht hc0, mul_nonneg (sub_nonneg.mpr ht1) hc0]
  have htc0 : 0≤t*rescueRefinedTrigger d j := mul_nonneg ht hc0
  have hα : 0<repairSurvival d j+3*repairHazard d j/4+t*rescueRefinedTrigger d j/4 := by
    rw [← repairGateMean_decomposition]
    linarith
  have hr := rescuePrivateClock_bounds d t hd ht ht1
  have hprivate := rescuePrivateClock_product d j t
  have hqr : t*rescueRefinedTrigger d j/4 ≤ repairSurvival d j*rescuePrivateClock d t := by
    rw [hprivate]
    linarith
  have hh := rescue_gate_refined_comparison net (repairSurvival d j) (repairHazard d j)
    (t*rescueRefinedTrigger d j) (rescuePrivateClock d t) (by linarith) ha.1.le htc0 hr.1 hα
    (by linarith) hqr (le_of_eq hprivate)
  dsimp only at hh
  rw [← repairGateMean_decomposition] at hh
  change _ ≤ (gateInflation (rescueRefinedAlpha d j t) (repairHazard d j) (t*rescueRefinedTrigger d j)*
    rescueRefinedAlpha d j t)^Fintype.card E * redirectionInclusion net (rescueRefinedTime d j t) Finset.univ at hh
  rw [refined_gateInflation] at hh
  exact hh

/-- The coarse gate comparator, with the exact trigger minimum and physical rank condition. -/
theorem rescue_gate_coarse_path (net : RedirectionIncidence E B) (d j t : ℝ)
    (hd : 5≤d) (hj : 2≤j) (hphys : 2*j≤d+1) (ht : 0≤t) (ht1 : t≤1) :
    rescueGateAverage net (repairSurvival d j) (repairHazard d j)
      (t*rescueCoarseTrigger d j) (rescuePrivateClock d t) ≤
      (Real.sqrt (rescueCoarseVariance d j (rescueCoarseTrigger d j) t)*rescueCoarseAlpha d j t)^Fintype.card E *
        redirectionInclusion net (rescueCoarseTime d j t) Finset.univ := by
  have hq := repairSurvival_bounds d j hd hj
  have ha := repairHazard_bounds d j hd hj
  have hc := rescueRefinedTrigger_bounds d j hd hj
  have hcc := rescueCoarseTrigger_lower d j hd hj hphys
  have hc0 : 0≤rescueCoarseTrigger d j := (by positivity : 0≤1/d).trans (hc.1.trans hcc)
  have hg := repairGateMean_bounds d j hd hj
  have hr := rescuePrivateClock_bounds d t hd ht ht1
  have hprivate : repairSurvival d j*rescuePrivateClock d t ≤
      repairSurvival d j/3+t*rescueCoarseTrigger d j/6 := by
    rw [rescuePrivateClock_product]
    have hh := mul_le_mul_of_nonneg_left hcc ht
    linarith
  have hh := rescue_gate_coarse_comparison net (repairSurvival d j) (repairHazard d j)
    (t*rescueCoarseTrigger d j) (rescuePrivateClock d t) (by linarith) ha.1.le
    (mul_nonneg ht hc0) hr.1 (by rw [← repairGateMean_decomposition]; linarith) hprivate
  dsimp only at hh
  rw [← repairGateMean_decomposition] at hh
  change _ ≤ (gateInflation (repairGateMean d j) (repairHazard d j) (t*rescueCoarseTrigger d j)*
    rescueCoarseAlpha d j t)^Fintype.card E * redirectionInclusion net (rescueCoarseTime d j t) Finset.univ at hh
  rw [coarse_gateInflation] at hh
  exact hh

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem rescue_refined_row_intensity (d j t : ℝ) (hd : 5≤d) (hj : 2≤j) (ht : 0≤t) :
    rescueRefinedAlpha d j t*((3+rescueRefinedTime d j t)/18) =
      rescueRowMean d j (rescueRefinedTrigger d j) t := by
  have hq := repairSurvival_bounds d j hd hj
  have hc := rescueRefinedTrigger_bounds d j hd hj
  have hg := repairGateMean_bounds d j hd hj
  have hc0 : 0≤rescueRefinedTrigger d j := (by positivity : 0≤1/d).trans hc.1
  have hα : 0<rescueRefinedAlpha d j t := by
    unfold rescueRefinedAlpha
    nlinarith [mul_nonneg ht hc0]
  unfold rescueRefinedTime
  field_simp
  unfold rescueRefinedAlpha rescueRowMean repairGateMean repairSurvival
  ring

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem rescue_coarse_row_intensity (d j t : ℝ) (hd : 5≤d) (hj : 2≤j)
    (hphys : 2*j≤d+1) (ht : 0≤t) :
    rescueCoarseAlpha d j t*((3+rescueCoarseTime d j t)/18) =
      rescueRowMean d j (rescueCoarseTrigger d j) t := by
  have hc := rescueRefinedTrigger_bounds d j hd hj
  have hcc := rescueCoarseTrigger_lower d j hd hj hphys
  have hc0 : 0≤rescueCoarseTrigger d j := (by positivity : 0≤1/d).trans (hc.1.trans hcc)
  have hg := repairGateMean_bounds d j hd hj
  have hα : 0<rescueCoarseAlpha d j t := by
    unfold rescueCoarseAlpha
    nlinarith [mul_nonneg ht hc0]
  unfold rescueCoarseTime
  field_simp
  unfold rescueCoarseAlpha rescueRowMean repairGateMean repairSurvival
  ring

end PoissonReserve.R019
