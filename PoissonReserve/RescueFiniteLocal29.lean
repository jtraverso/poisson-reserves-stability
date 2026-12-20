module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j2 : RescueFiniteLocalCheck 29 2 := by
  have ht : rescueRatTime 29 2 = (1460 / 1499 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1460 / 1499 : ℚ) ≤ (33016471 / 34779087 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j3 : RescueFiniteLocalCheck 29 3 := by
  have ht : rescueRatTime 29 3 = (488 / 501 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (488 / 501 : ℚ) ≤ (7376693 / 7770350 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j4 : RescueFiniteLocalCheck 29 4 := by
  have ht : rescueRatTime 29 4 = (1468 / 1507 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1468 / 1507 : ℚ) ≤ (33374248 / 35154567 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j5 : RescueFiniteLocalCheck 29 5 := by
  have ht : rescueRatTime 29 5 = (1472 / 1511 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1472 / 1511 : ℚ) ≤ (9586817 / 10098018 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j6 : RescueFiniteLocalCheck 29 6 := by
  have ht : rescueRatTime 29 6 = (492 / 505 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (492 / 505 : ℚ) ≤ (3748217 / 3948007 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j7 : RescueFiniteLocalCheck 29 7 := by
  have ht : rescueRatTime 29 7 = (1480 / 1519 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1480 / 1519 : ℚ) ≤ (67829057 / 71443134 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j8 : RescueFiniteLocalCheck 29 8 := by
  have ht : rescueRatTime 29 8 = (1484 / 1523 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1484 / 1523 : ℚ) ≤ (4870798 / 5130225 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j9 : RescueFiniteLocalCheck 29 9 := by
  have ht : rescueRatTime 29 9 = (496 / 509 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (496 / 509 : ℚ) ≤ (7617139 / 8022686 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j10 : RescueFiniteLocalCheck 29 10 := by
  have ht : rescueRatTime 29 10 = (1492 / 1531 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1492 / 1531 : ℚ) ≤ (34459147 / 36293103 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j11 : RescueFiniteLocalCheck 29 11 := by
  have ht : rescueRatTime 29 11 = (1496 / 1535 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1496 / 1535 : ℚ) ≤ (69283301 / 72969246 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j12 : RescueFiniteLocalCheck 29 12 := by
  have ht : rescueRatTime 29 12 = (500 / 513 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (500 / 513 : ℚ) ≤ (552772 / 582169 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j13 : RescueFiniteLocalCheck 29 13 := by
  have ht : rescueRatTime 29 13 = (1504 / 1543 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1504 / 1543 : ℚ) ≤ (70016207 / 73738350 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d29_j14 : RescueFiniteLocalCheck 29 14 := by
  have ht : rescueRatTime 29 14 = (116 / 119 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (116 / 119 : ℚ) ≤ (208237 / 219303 : ℚ)
  decide +kernel

theorem rescue_finite_local_d29 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 14) :
    RescueFiniteLocalCheck 29 j := by
  interval_cases j
  · exact rescue_finite_local_d29_j2
  · exact rescue_finite_local_d29_j3
  · exact rescue_finite_local_d29_j4
  · exact rescue_finite_local_d29_j5
  · exact rescue_finite_local_d29_j6
  · exact rescue_finite_local_d29_j7
  · exact rescue_finite_local_d29_j8
  · exact rescue_finite_local_d29_j9
  · exact rescue_finite_local_d29_j10
  · exact rescue_finite_local_d29_j11
  · exact rescue_finite_local_d29_j12
  · exact rescue_finite_local_d29_j13
  · exact rescue_finite_local_d29_j14
end PoissonReserve.R019
