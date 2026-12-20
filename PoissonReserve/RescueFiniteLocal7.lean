module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d7_j2 : RescueFiniteLocalCheck 7 2 := by
  have ht : rescueRatTime 7 2 = (26 / 29 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (26 / 29 : ℚ) ≤ (409 / 441 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d7_j3 : RescueFiniteLocalCheck 7 3 := by
  have ht : rescueRatTime 7 3 = (28 / 31 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (28 / 31 : ℚ) ≤ (1882 / 2025 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d7_j4 : RescueFiniteLocalCheck 7 4 := by
  have ht : rescueRatTime 7 4 = (10 / 11 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (10 / 11 : ℚ) ≤ (3337 / 3584 : ℚ)
  decide +kernel

theorem rescue_finite_local_d7 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 4) :
    RescueFiniteLocalCheck 7 j := by
  interval_cases j
  · exact rescue_finite_local_d7_j2
  · exact rescue_finite_local_d7_j3
  · exact rescue_finite_local_d7_j4
end PoissonReserve.R019
