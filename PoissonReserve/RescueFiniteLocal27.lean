module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j2 : RescueFiniteLocalCheck 27 2 := by
  have ht : rescueRatTime 27 2 = (313 / 322 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (313 / 322 : ℚ) ≤ (24330583 / 25643772 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j3 : RescueFiniteLocalCheck 27 3 := by
  have ht : rescueRatTime 27 3 = (314 / 323 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (314 / 323 : ℚ) ≤ (3060497 / 3225600 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j4 : RescueFiniteLocalCheck 27 4 := by
  have ht : rescueRatTime 27 4 = (35 / 36 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (35 / 36 : ℚ) ≤ (43453 / 45796 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j5 : RescueFiniteLocalCheck 27 5 := by
  have ht : rescueRatTime 27 5 = (316 / 325 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (316 / 325 : ℚ) ≤ (221359 / 233289 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j6 : RescueFiniteLocalCheck 27 6 := by
  have ht : rescueRatTime 27 6 = (317 / 326 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (317 / 326 : ℚ) ≤ (24947047 / 26290908 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j7 : RescueFiniteLocalCheck 27 7 := by
  have ht : rescueRatTime 27 7 = (106 / 109 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (106 / 109 : ℚ) ≤ (87161 / 91854 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j8 : RescueFiniteLocalCheck 27 8 := by
  have ht : rescueRatTime 27 8 = (319 / 328 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (319 / 328 : ℚ) ≤ (25258171 / 26617500 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j9 : RescueFiniteLocalCheck 27 9 := by
  have ht : rescueRatTime 27 9 = (320 / 329 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (320 / 329 : ℚ) ≤ (3176807 / 3347694 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j10 : RescueFiniteLocalCheck 27 10 := by
  have ht : rescueRatTime 27 10 = (107 / 110 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (107 / 110 : ℚ) ≤ (2841247 / 2994012 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j11 : RescueFiniteLocalCheck 27 11 := by
  have ht : rescueRatTime 27 11 = (322 / 331 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (322 / 331 : ℚ) ≤ (459437 / 484128 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j12 : RescueFiniteLocalCheck 27 12 := by
  have ht : rescueRatTime 27 12 = (323 / 332 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (323 / 332 : ℚ) ≤ (3698029 / 3896676 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j13 : RescueFiniteLocalCheck 27 13 := by
  have ht : rescueRatTime 27 13 = (36 / 37 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (36 / 37 : ℚ) ≤ (20096 / 21175 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d27_j14 : RescueFiniteLocalCheck 27 14 := by
  have ht : rescueRatTime 27 14 = (325 / 334 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (325 / 334 : ℚ) ≤ (26203111 / 27609372 : ℚ)
  decide +kernel

theorem rescue_finite_local_d27 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 14) :
    RescueFiniteLocalCheck 27 j := by
  interval_cases j
  · exact rescue_finite_local_d27_j2
  · exact rescue_finite_local_d27_j3
  · exact rescue_finite_local_d27_j4
  · exact rescue_finite_local_d27_j5
  · exact rescue_finite_local_d27_j6
  · exact rescue_finite_local_d27_j7
  · exact rescue_finite_local_d27_j8
  · exact rescue_finite_local_d27_j9
  · exact rescue_finite_local_d27_j10
  · exact rescue_finite_local_d27_j11
  · exact rescue_finite_local_d27_j12
  · exact rescue_finite_local_d27_j13
  · exact rescue_finite_local_d27_j14
end PoissonReserve.R019
