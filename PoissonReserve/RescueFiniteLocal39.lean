module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j2 : RescueFiniteLocalCheck 39 2 := by
  have ht : rescueRatTime 39 2 = (1370 / 1397 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1370 / 1397 : ℚ) ≤ (14430287 / 15171534 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j3 : RescueFiniteLocalCheck 39 3 := by
  have ht : rescueRatTime 39 3 = (1372 / 1399 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1372 / 1399 : ℚ) ≤ (4134862 / 4347225 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j4 : RescueFiniteLocalCheck 39 4 := by
  have ht : rescueRatTime 39 4 = (458 / 467 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (458 / 467 : ℚ) ≤ (6450581 / 6781824 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j5 : RescueFiniteLocalCheck 39 5 := by
  have ht : rescueRatTime 39 5 = (1376 / 1403 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1376 / 1403 : ℚ) ≤ (58222631 / 61211934 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j6 : RescueFiniteLocalCheck 39 6 := by
  have ht : rescueRatTime 39 6 = (1378 / 1405 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1378 / 1405 : ℚ) ≤ (29195137 / 30693852 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j7 : RescueFiniteLocalCheck 39 7 := by
  have ht : rescueRatTime 39 7 = (460 / 469 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (460 / 469 : ℚ) ≤ (3253231 / 3420207 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j8 : RescueFiniteLocalCheck 39 8 := by
  have ht : rescueRatTime 39 8 = (1382 / 1409 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1382 / 1409 : ℚ) ≤ (8389469 / 8820000 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j9 : RescueFiniteLocalCheck 39 9 := by
  have ht : rescueRatTime 39 9 = (1384 / 1411 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1384 / 1411 : ℚ) ≤ (58894649 / 61916526 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j10 : RescueFiniteLocalCheck 39 10 := by
  have ht : rescueRatTime 39 10 = (154 / 157 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (154 / 157 : ℚ) ≤ (13021 / 13689 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j11 : RescueFiniteLocalCheck 39 11 := by
  have ht : rescueRatTime 39 11 = (1388 / 1415 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1388 / 1415 : ℚ) ≤ (29616052 / 31135167 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j12 : RescueFiniteLocalCheck 39 12 := by
  have ht : rescueRatTime 39 12 = (1390 / 1417 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1390 / 1417 : ℚ) ≤ (59401193 / 62447616 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j13 : RescueFiniteLocalCheck 39 13 := by
  have ht : rescueRatTime 39 13 = (464 / 473 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (464 / 473 : ℚ) ≤ (6618947 / 6958350 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j14 : RescueFiniteLocalCheck 39 14 := by
  have ht : rescueRatTime 39 14 = (1394 / 1421 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1394 / 1421 : ℚ) ≤ (29870047 / 31401468 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j15 : RescueFiniteLocalCheck 39 15 := by
  have ht : rescueRatTime 39 15 = (1396 / 1423 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1396 / 1423 : ℚ) ≤ (4279279 / 4498641 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j16 : RescueFiniteLocalCheck 39 16 := by
  have ht : rescueRatTime 39 16 = (466 / 475 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (466 / 475 : ℚ) ≤ (6675551 / 7017696 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j17 : RescueFiniteLocalCheck 39 17 := by
  have ht : rescueRatTime 39 17 = (1400 / 1427 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1400 / 1427 : ℚ) ≤ (8607179 / 9048258 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j18 : RescueFiniteLocalCheck 39 18 := by
  have ht : rescueRatTime 39 18 = (1402 / 1429 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1402 / 1429 : ℚ) ≤ (15105197 / 15879150 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j19 : RescueFiniteLocalCheck 39 19 := by
  have ht : rescueRatTime 39 19 = (52 / 53 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (52 / 53 : ℚ) ≤ (41558 / 43687 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d39_j20 : RescueFiniteLocalCheck 39 20 := by
  have ht : rescueRatTime 39 20 = (1406 / 1433 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1406 / 1433 : ℚ) ≤ (60762581 / 63874944 : ℚ)
  decide +kernel

theorem rescue_finite_local_d39 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 20) :
    RescueFiniteLocalCheck 39 j := by
  interval_cases j
  · exact rescue_finite_local_d39_j2
  · exact rescue_finite_local_d39_j3
  · exact rescue_finite_local_d39_j4
  · exact rescue_finite_local_d39_j5
  · exact rescue_finite_local_d39_j6
  · exact rescue_finite_local_d39_j7
  · exact rescue_finite_local_d39_j8
  · exact rescue_finite_local_d39_j9
  · exact rescue_finite_local_d39_j10
  · exact rescue_finite_local_d39_j11
  · exact rescue_finite_local_d39_j12
  · exact rescue_finite_local_d39_j13
  · exact rescue_finite_local_d39_j14
  · exact rescue_finite_local_d39_j15
  · exact rescue_finite_local_d39_j16
  · exact rescue_finite_local_d39_j17
  · exact rescue_finite_local_d39_j18
  · exact rescue_finite_local_d39_j19
  · exact rescue_finite_local_d39_j20
end PoissonReserve.R019
