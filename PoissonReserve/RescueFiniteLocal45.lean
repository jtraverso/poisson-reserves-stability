module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j2 : RescueFiniteLocalCheck 45 2 := by
  have ht : rescueRatTime 45 2 = (3700 / 3763 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3700 / 3763 : ℚ) ≤ (209919979 / 220540383 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j3 : RescueFiniteLocalCheck 45 3 := by
  have ht : rescueRatTime 45 3 = (3704 / 3767 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3704 / 3767 : ℚ) ≤ (420740141 / 442024254 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j4 : RescueFiniteLocalCheck 45 4 := by
  have ht : rescueRatTime 45 4 = (412 / 419 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (412 / 419 : ℚ) ≤ (2602724 / 2734375 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j5 : RescueFiniteLocalCheck 45 5 := by
  have ht : rescueRatTime 45 5 = (3712 / 3775 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3712 / 3775 : ℚ) ≤ (422543399 / 443914254 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j6 : RescueFiniteLocalCheck 45 6 := by
  have ht : rescueRatTime 45 6 = (3716 / 3779 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3716 / 3779 : ℚ) ≤ (211723237 / 222430383 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j7 : RescueFiniteLocalCheck 45 7 := by
  have ht : rescueRatTime 45 7 = (1240 / 1261 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1240 / 1261 : ℚ) ≤ (47150057 / 49534254 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j8 : RescueFiniteLocalCheck 45 8 := by
  have ht : rescueRatTime 45 8 = (532 / 541 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (532 / 541 : ℚ) ≤ (619906 / 651249 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j9 : RescueFiniteLocalCheck 45 9 := by
  have ht : rescueRatTime 45 9 = (3728 / 3791 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3728 / 3791 : ℚ) ≤ (426161483 / 447706350 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j10 : RescueFiniteLocalCheck 45 10 := by
  have ht : rescueRatTime 45 10 = (1244 / 1265 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1244 / 1265 : ℚ) ≤ (23726023 / 24925383 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j11 : RescueFiniteLocalCheck 45 11 := by
  have ht : rescueRatTime 45 11 = (3736 / 3799 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3736 / 3799 : ℚ) ≤ (427976309 / 449608446 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j12 : RescueFiniteLocalCheck 45 12 := by
  have ht : rescueRatTime 45 12 = (3740 / 3803 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3740 / 3803 : ℚ) ≤ (214442584 / 225280503 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j13 : RescueFiniteLocalCheck 45 13 := by
  have ht : rescueRatTime 45 13 = (416 / 423 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (416 / 423 : ℚ) ≤ (5306111 / 5574254 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j14 : RescueFiniteLocalCheck 45 14 := by
  have ht : rescueRatTime 45 14 = (3748 / 3811 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3748 / 3811 : ℚ) ≤ (215352889 / 226234575 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j15 : RescueFiniteLocalCheck 45 15 := by
  have ht : rescueRatTime 45 15 = (536 / 545 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (536 / 545 : ℚ) ≤ (8808521 / 9253566 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j16 : RescueFiniteLocalCheck 45 16 := by
  have ht : rescueRatTime 45 16 = (1252 / 1273 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1252 / 1273 : ℚ) ≤ (24029458 / 25243407 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j17 : RescueFiniteLocalCheck 45 17 := by
  have ht : rescueRatTime 45 17 = (3760 / 3823 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3760 / 3823 : ℚ) ≤ (433443923 / 455338926 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j18 : RescueFiniteLocalCheck 45 18 := by
  have ht : rescueRatTime 45 18 = (3764 / 3827 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3764 / 3827 : ℚ) ≤ (217179283 / 228148767 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j19 : RescueFiniteLocalCheck 45 19 := by
  have ht : rescueRatTime 45 19 = (1256 / 1277 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1256 / 1277 : ℚ) ≤ (48363797 / 50806350 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j20 : RescueFiniteLocalCheck 45 20 := by
  have ht : rescueRatTime 45 20 = (3772 / 3835 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3772 / 3835 : ℚ) ≤ (218095372 / 229108887 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j21 : RescueFiniteLocalCheck 45 21 := by
  have ht : rescueRatTime 45 21 = (3776 / 3839 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3776 / 3839 : ℚ) ≤ (437108279 / 459179406 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d45_j22 : RescueFiniteLocalCheck 45 22 := by
  have ht : rescueRatTime 45 22 = (60 / 61 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (60 / 61 : ℚ) ≤ (7883 / 8281 : ℚ)
  decide +kernel

theorem rescue_finite_local_d45 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 22) :
    RescueFiniteLocalCheck 45 j := by
  interval_cases j
  · exact rescue_finite_local_d45_j2
  · exact rescue_finite_local_d45_j3
  · exact rescue_finite_local_d45_j4
  · exact rescue_finite_local_d45_j5
  · exact rescue_finite_local_d45_j6
  · exact rescue_finite_local_d45_j7
  · exact rescue_finite_local_d45_j8
  · exact rescue_finite_local_d45_j9
  · exact rescue_finite_local_d45_j10
  · exact rescue_finite_local_d45_j11
  · exact rescue_finite_local_d45_j12
  · exact rescue_finite_local_d45_j13
  · exact rescue_finite_local_d45_j14
  · exact rescue_finite_local_d45_j15
  · exact rescue_finite_local_d45_j16
  · exact rescue_finite_local_d45_j17
  · exact rescue_finite_local_d45_j18
  · exact rescue_finite_local_d45_j19
  · exact rescue_finite_local_d45_j20
  · exact rescue_finite_local_d45_j21
  · exact rescue_finite_local_d45_j22
end PoissonReserve.R019
