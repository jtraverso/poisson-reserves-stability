module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d9_j2 : RescueFiniteLocalCheck 9 2 := by
  have ht : rescueRatTime 9 2 = (100 / 109 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (100 / 109 : ℚ) ≤ (165196 / 176967 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d9_j3 : RescueFiniteLocalCheck 9 3 := by
  have ht : rescueRatTime 9 3 = (104 / 113 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (104 / 113 : ℚ) ≤ (356117 / 381150 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d9_j4 : RescueFiniteLocalCheck 9 4 := by
  have ht : rescueRatTime 9 4 = (12 / 13 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (12 / 13 : ℚ) ≤ (2363 / 2527 : ℚ)
  decide +kernel

theorem rescue_finite_local_d9 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 4) :
    RescueFiniteLocalCheck 9 j := by
  interval_cases j
  · exact rescue_finite_local_d9_j2
  · exact rescue_finite_local_d9_j3
  · exact rescue_finite_local_d9_j4
end PoissonReserve.R019
