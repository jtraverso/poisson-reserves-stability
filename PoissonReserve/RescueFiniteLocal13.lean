module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d13_j2 : RescueFiniteLocalCheck 13 2 := by
  have ht : rescueRatTime 13 2 = (244 / 259 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (244 / 259 : ℚ) ≤ (955651 / 1016127 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d13_j3 : RescueFiniteLocalCheck 13 3 := by
  have ht : rescueRatTime 13 3 = (248 / 263 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (248 / 263 : ℚ) ≤ (1972493 / 2096766 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d13_j4 : RescueFiniteLocalCheck 13 4 := by
  have ht : rescueRatTime 13 4 = (84 / 89 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (84 / 89 : ℚ) ≤ (16148 / 17161 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d13_j5 : RescueFiniteLocalCheck 13 5 := by
  have ht : rescueRatTime 13 5 = (256 / 271 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (256 / 271 : ℚ) ≤ (299681 / 318402 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d13_j6 : RescueFiniteLocalCheck 13 6 := by
  have ht : rescueRatTime 13 6 = (52 / 55 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (52 / 55 : ℚ) ≤ (43237 / 45927 : ℚ)
  decide +kernel

theorem rescue_finite_local_d13 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 6) :
    RescueFiniteLocalCheck 13 j := by
  interval_cases j
  · exact rescue_finite_local_d13_j2
  · exact rescue_finite_local_d13_j3
  · exact rescue_finite_local_d13_j4
  · exact rescue_finite_local_d13_j5
  · exact rescue_finite_local_d13_j6
end PoissonReserve.R019
