module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d5_j2 : RescueFiniteLocalCheck 5 2 := by
  have ht : rescueRatTime 5 2 = (20 / 23 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (20 / 23 : ℚ) ≤ (7009 / 7623 : ℚ)
  decide +kernel

theorem rescue_finite_local_d5 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 2) :
    RescueFiniteLocalCheck 5 j := by
  interval_cases j
  · exact rescue_finite_local_d5_j2
end PoissonReserve.R019
