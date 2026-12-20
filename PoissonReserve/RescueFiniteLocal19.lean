module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d19_j2 : RescueFiniteLocalCheck 19 2 := by
  have ht : rescueRatTime 19 2 = (145 / 151 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (145 / 151 : ℚ) ≤ (5290021 / 5594652 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d19_j3 : RescueFiniteLocalCheck 19 3 := by
  have ht : rescueRatTime 19 3 = (73 / 76 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (73 / 76 : ℚ) ≤ (1340419 / 1417500 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d19_j4 : RescueFiniteLocalCheck 19 4 := by
  have ht : rescueRatTime 19 4 = (49 / 51 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (49 / 51 : ℚ) ≤ (86251 / 91204 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d19_j5 : RescueFiniteLocalCheck 19 5 := by
  have ht : rescueRatTime 19 5 = (74 / 77 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (74 / 77 : ℚ) ≤ (43019 / 45486 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d19_j6 : RescueFiniteLocalCheck 19 6 := by
  have ht : rescueRatTime 19 6 = (149 / 155 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (149 / 155 : ℚ) ≤ (5579533 / 5899068 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d19_j7 : RescueFiniteLocalCheck 19 7 := by
  have ht : rescueRatTime 19 7 = (25 / 26 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (25 / 26 : ℚ) ≤ (22433 / 23716 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d19_j8 : RescueFiniteLocalCheck 19 8 := by
  have ht : rescueRatTime 19 8 = (151 / 157 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (151 / 157 : ℚ) ≤ (5727181 / 6054300 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d19_j9 : RescueFiniteLocalCheck 19 9 := by
  have ht : rescueRatTime 19 9 = (76 / 79 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (76 / 79 : ℚ) ≤ (90652 / 95823 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d19_j10 : RescueFiniteLocalCheck 19 10 := by
  have ht : rescueRatTime 19 10 = (51 / 53 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (51 / 53 : ℚ) ≤ (652973 / 690172 : ℚ)
  decide +kernel

theorem rescue_finite_local_d19 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 10) :
    RescueFiniteLocalCheck 19 j := by
  interval_cases j
  · exact rescue_finite_local_d19_j2
  · exact rescue_finite_local_d19_j3
  · exact rescue_finite_local_d19_j4
  · exact rescue_finite_local_d19_j5
  · exact rescue_finite_local_d19_j6
  · exact rescue_finite_local_d19_j7
  · exact rescue_finite_local_d19_j8
  · exact rescue_finite_local_d19_j9
  · exact rescue_finite_local_d19_j10
end PoissonReserve.R019
