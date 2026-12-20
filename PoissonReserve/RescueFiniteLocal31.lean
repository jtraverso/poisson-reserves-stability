module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j2 : RescueFiniteLocalCheck 31 2 := by
  have ht : rescueRatTime 31 2 = (842 / 863 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (842 / 863 : ℚ) ≤ (21922031 / 23081184 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j3 : RescueFiniteLocalCheck 31 3 := by
  have ht : rescueRatTime 31 3 = (844 / 865 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (844 / 865 : ℚ) ≤ (11012473 / 11594583 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j4 : RescueFiniteLocalCheck 31 4 := by
  have ht : rescueRatTime 31 4 = (282 / 289 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (282 / 289 : ℚ) ≤ (1229339 / 1294300 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j5 : RescueFiniteLocalCheck 31 5 := by
  have ht : rescueRatTime 31 5 = (848 / 869 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (848 / 869 : ℚ) ≤ (22231499 / 23405886 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j6 : RescueFiniteLocalCheck 31 6 := by
  have ht : rescueRatTime 31 6 = (850 / 871 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (850 / 871 : ℚ) ≤ (22335137 / 23514624 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j7 : RescueFiniteLocalCheck 31 7 := by
  have ht : rescueRatTime 31 7 = (284 / 291 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (284 / 291 : ℚ) ≤ (1246612 / 1312423 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j8 : RescueFiniteLocalCheck 31 8 := by
  have ht : rescueRatTime 31 8 = (122 / 125 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (122 / 125 : ℚ) ≤ (57508 / 60543 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j9 : RescueFiniteLocalCheck 31 9 := by
  have ht : rescueRatTime 31 9 = (856 / 877 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (856 / 877 : ℚ) ≤ (22647497 / 23842350 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j10 : RescueFiniteLocalCheck 31 10 := by
  have ht : rescueRatTime 31 10 = (286 / 293 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (286 / 293 : ℚ) ≤ (2528011 / 2661344 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j11 : RescueFiniteLocalCheck 31 11 := by
  have ht : rescueRatTime 31 11 = (860 / 881 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (860 / 881 : ℚ) ≤ (11428471 / 12031047 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j12 : RescueFiniteLocalCheck 31 12 := by
  have ht : rescueRatTime 31 12 = (862 / 883 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (862 / 883 : ℚ) ≤ (11481013 / 12086172 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j13 : RescueFiniteLocalCheck 31 13 := by
  have ht : rescueRatTime 31 13 = (288 / 295 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (288 / 295 : ℚ) ≤ (2563039 / 2698094 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j14 : RescueFiniteLocalCheck 31 14 := by
  have ht : rescueRatTime 31 14 = (866 / 887 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (866 / 887 : ℚ) ≤ (23172917 / 24393600 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j15 : RescueFiniteLocalCheck 31 15 := by
  have ht : rescueRatTime 31 15 = (124 / 127 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (124 / 127 : ℚ) ≤ (33934 / 35721 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d31_j16 : RescueFiniteLocalCheck 31 16 := by
  have ht : rescueRatTime 31 16 = (290 / 297 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (290 / 297 : ℚ) ≤ (649577 / 683774 : ℚ)
  decide +kernel

theorem rescue_finite_local_d31 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 16) :
    RescueFiniteLocalCheck 31 j := by
  interval_cases j
  · exact rescue_finite_local_d31_j2
  · exact rescue_finite_local_d31_j3
  · exact rescue_finite_local_d31_j4
  · exact rescue_finite_local_d31_j5
  · exact rescue_finite_local_d31_j6
  · exact rescue_finite_local_d31_j7
  · exact rescue_finite_local_d31_j8
  · exact rescue_finite_local_d31_j9
  · exact rescue_finite_local_d31_j10
  · exact rescue_finite_local_d31_j11
  · exact rescue_finite_local_d31_j12
  · exact rescue_finite_local_d31_j13
  · exact rescue_finite_local_d31_j14
  · exact rescue_finite_local_d31_j15
  · exact rescue_finite_local_d31_j16
end PoissonReserve.R019
