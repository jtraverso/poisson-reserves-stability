module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d21_j2 : RescueFiniteLocalCheck 21 2 := by
  have ht : rescueRatTime 21 2 = (724 / 751 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (724 / 751 : ℚ) ≤ (1172611 / 1238769 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d21_j3 : RescueFiniteLocalCheck 21 3 := by
  have ht : rescueRatTime 21 3 = (728 / 755 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (728 / 755 : ℚ) ≤ (2370707 / 2504322 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d21_j4 : RescueFiniteLocalCheck 21 4 := by
  have ht : rescueRatTime 21 4 = (244 / 253 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (244 / 253 : ℚ) ≤ (931906 / 984375 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d21_j5 : RescueFiniteLocalCheck 21 5 := by
  have ht : rescueRatTime 21 5 = (736 / 763 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (736 / 763 : ℚ) ≤ (16954631 / 17908254 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d21_j6 : RescueFiniteLocalCheck 21 6 := by
  have ht : rescueRatTime 21 6 = (740 / 767 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (740 / 767 : ℚ) ≤ (8567959 / 9049383 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d21_j7 : RescueFiniteLocalCheck 21 7 := by
  have ht : rescueRatTime 21 7 = (248 / 257 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (248 / 257 : ℚ) ≤ (1924241 / 2032254 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d21_j8 : RescueFiniteLocalCheck 21 8 := by
  have ht : rescueRatTime 21 8 = (748 / 775 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (748 / 775 : ℚ) ≤ (8750692 / 9241407 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d21_j9 : RescueFiniteLocalCheck 21 9 := by
  have ht : rescueRatTime 21 9 = (752 / 779 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (752 / 779 : ℚ) ≤ (2526509 / 2668050 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d21_j10 : RescueFiniteLocalCheck 21 10 := by
  have ht : rescueRatTime 21 10 = (28 / 29 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (28 / 29 : ℚ) ≤ (1751 / 1849 : ℚ)
  decide +kernel

theorem rescue_finite_local_d21 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 10) :
    RescueFiniteLocalCheck 21 j := by
  interval_cases j
  · exact rescue_finite_local_d21_j2
  · exact rescue_finite_local_d21_j3
  · exact rescue_finite_local_d21_j4
  · exact rescue_finite_local_d21_j5
  · exact rescue_finite_local_d21_j6
  · exact rescue_finite_local_d21_j7
  · exact rescue_finite_local_d21_j8
  · exact rescue_finite_local_d21_j9
  · exact rescue_finite_local_d21_j10
end PoissonReserve.R019
