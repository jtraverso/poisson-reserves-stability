module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j2 : RescueFiniteLocalCheck 23 2 := by
  have ht : rescueRatTime 23 2 = (442 / 457 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (442 / 457 : ℚ) ≤ (3048709 / 3217788 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j3 : RescueFiniteLocalCheck 23 3 := by
  have ht : rescueRatTime 23 3 = (148 / 153 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (148 / 153 : ℚ) ≤ (341764 / 360703 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j4 : RescueFiniteLocalCheck 23 4 := by
  have ht : rescueRatTime 23 4 = (446 / 461 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (446 / 461 : ℚ) ≤ (6206327 / 6549984 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j5 : RescueFiniteLocalCheck 23 5 := by
  have ht : rescueRatTime 23 5 = (448 / 463 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (448 / 463 : ℚ) ≤ (894449 / 943938 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j6 : RescueFiniteLocalCheck 23 6 := by
  have ht : rescueRatTime 23 6 = (30 / 31 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (30 / 31 : ℚ) ≤ (3509 / 3703 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j7 : RescueFiniteLocalCheck 23 7 := by
  have ht : rescueRatTime 23 7 = (452 / 467 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (452 / 467 : ℚ) ≤ (455107 / 480249 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j8 : RescueFiniteLocalCheck 23 8 := by
  have ht : rescueRatTime 23 8 = (454 / 469 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (454 / 469 : ℚ) ≤ (6427037 / 6781824 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j9 : RescueFiniteLocalCheck 23 9 := by
  have ht : rescueRatTime 23 9 = (152 / 157 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (152 / 157 : ℚ) ≤ (720313 / 760046 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j10 : RescueFiniteLocalCheck 23 10 := by
  have ht : rescueRatTime 23 10 = (458 / 473 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (458 / 473 : ℚ) ≤ (3269419 / 3449628 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j11 : RescueFiniteLocalCheck 23 11 := by
  have ht : rescueRatTime 23 11 = (92 / 95 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (92 / 95 : ℚ) ≤ (131902 / 139167 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d23_j12 : RescueFiniteLocalCheck 23 12 := by
  have ht : rescueRatTime 23 12 = (154 / 159 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (154 / 159 : ℚ) ≤ (105581 / 111392 : ℚ)
  decide +kernel

theorem rescue_finite_local_d23 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 12) :
    RescueFiniteLocalCheck 23 j := by
  interval_cases j
  · exact rescue_finite_local_d23_j2
  · exact rescue_finite_local_d23_j3
  · exact rescue_finite_local_d23_j4
  · exact rescue_finite_local_d23_j5
  · exact rescue_finite_local_d23_j6
  · exact rescue_finite_local_d23_j7
  · exact rescue_finite_local_d23_j8
  · exact rescue_finite_local_d23_j9
  · exact rescue_finite_local_d23_j10
  · exact rescue_finite_local_d23_j11
  · exact rescue_finite_local_d23_j12
end PoissonReserve.R019
