module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d15_j2 : RescueFiniteLocalCheck 15 2 := by
  have ht : rescueRatTime 15 2 = (170 / 179 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (170 / 179 : ℚ) ≤ (919757 / 975744 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d15_j3 : RescueFiniteLocalCheck 15 3 := by
  have ht : rescueRatTime 15 3 = (172 / 181 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (172 / 181 : ℚ) ≤ (470467 / 499023 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d15_j4 : RescueFiniteLocalCheck 15 4 := by
  have ht : rescueRatTime 15 4 = (58 / 61 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (58 / 61 : ℚ) ≤ (13366 / 14175 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d15_j5 : RescueFiniteLocalCheck 15 5 := by
  have ht : rescueRatTime 15 5 = (176 / 185 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (176 / 185 : ℚ) ≤ (140573 / 149058 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d15_j6 : RescueFiniteLocalCheck 15 6 := by
  have ht : rescueRatTime 15 6 = (178 / 187 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (178 / 187 : ℚ) ≤ (1005911 / 1066464 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d15_j7 : RescueFiniteLocalCheck 15 7 := by
  have ht : rescueRatTime 15 7 = (20 / 21 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (20 / 21 : ℚ) ≤ (6346 / 6727 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d15_j8 : RescueFiniteLocalCheck 15 8 := by
  have ht : rescueRatTime 15 8 = (182 / 191 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (182 / 191 : ℚ) ≤ (75031 / 79524 : ℚ)
  decide +kernel

theorem rescue_finite_local_d15 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 8) :
    RescueFiniteLocalCheck 15 j := by
  interval_cases j
  · exact rescue_finite_local_d15_j2
  · exact rescue_finite_local_d15_j3
  · exact rescue_finite_local_d15_j4
  · exact rescue_finite_local_d15_j5
  · exact rescue_finite_local_d15_j6
  · exact rescue_finite_local_d15_j7
  · exact rescue_finite_local_d15_j8
end PoissonReserve.R019
