module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j2 : RescueFiniteLocalCheck 25 2 := by
  have ht : rescueRatTime 25 2 = (1060 / 1093 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1060 / 1093 : ℚ) ≤ (17483344 / 18438903 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j3 : RescueFiniteLocalCheck 25 3 := by
  have ht : rescueRatTime 25 3 = (1064 / 1097 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1064 / 1097 : ℚ) ≤ (5032403 / 5307282 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j4 : RescueFiniteLocalCheck 25 4 := by
  have ht : rescueRatTime 25 4 = (356 / 367 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (356 / 367 : ℚ) ≤ (1971551 / 2079175 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j5 : RescueFiniteLocalCheck 25 5 := by
  have ht : rescueRatTime 25 5 = (1072 / 1105 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1072 / 1105 : ℚ) ≤ (35749979 / 37700334 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j6 : RescueFiniteLocalCheck 25 6 := by
  have ht : rescueRatTime 25 6 = (1076 / 1109 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1076 / 1109 : ℚ) ≤ (18006502 / 18988263 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j7 : RescueFiniteLocalCheck 25 7 := by
  have ht : rescueRatTime 25 7 = (360 / 371 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (360 / 371 : ℚ) ≤ (4030777 / 4250414 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j8 : RescueFiniteLocalCheck 25 8 := by
  have ht : rescueRatTime 25 8 = (1084 / 1117 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1084 / 1117 : ℚ) ≤ (372877 / 393183 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j9 : RescueFiniteLocalCheck 25 9 := by
  have ht : rescueRatTime 25 9 = (1088 / 1121 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1088 / 1121 : ℚ) ≤ (36807863 / 38811150 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j10 : RescueFiniteLocalCheck 25 10 := by
  have ht : rescueRatTime 25 10 = (364 / 375 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (364 / 375 : ℚ) ≤ (294244 / 310249 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j11 : RescueFiniteLocalCheck 25 11 := by
  have ht : rescueRatTime 25 11 = (1096 / 1129 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1096 / 1129 : ℚ) ≤ (37342589 / 39372606 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d25_j12 : RescueFiniteLocalCheck 25 12 := by
  have ht : rescueRatTime 25 12 = (100 / 103 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (100 / 103 : ℚ) ≤ (155419 / 163863 : ℚ)
  decide +kernel

theorem rescue_finite_local_d25 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 12) :
    RescueFiniteLocalCheck 25 j := by
  interval_cases j
  · exact rescue_finite_local_d25_j2
  · exact rescue_finite_local_d25_j3
  · exact rescue_finite_local_d25_j4
  · exact rescue_finite_local_d25_j5
  · exact rescue_finite_local_d25_j6
  · exact rescue_finite_local_d25_j7
  · exact rescue_finite_local_d25_j8
  · exact rescue_finite_local_d25_j9
  · exact rescue_finite_local_d25_j10
  · exact rescue_finite_local_d25_j11
  · exact rescue_finite_local_d25_j12
end PoissonReserve.R019
