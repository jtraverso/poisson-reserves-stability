module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j2 : RescueFiniteLocalCheck 35 2 := by
  have ht : rescueRatTime 35 2 = (545 / 557 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (545 / 557 : ℚ) ≤ (10464607 / 11009124 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j3 : RescueFiniteLocalCheck 35 3 := by
  have ht : rescueRatTime 35 3 = (91 / 93 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (91 / 93 : ℚ) ≤ (291739 / 306916 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j4 : RescueFiniteLocalCheck 35 4 := by
  have ht : rescueRatTime 35 4 = (547 / 559 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (547 / 559 : ℚ) ≤ (73784689 / 77622300 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j5 : RescueFiniteLocalCheck 35 5 := by
  have ht : rescueRatTime 35 5 = (137 / 140 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (137 / 140 : ℚ) ≤ (4628227 / 4868892 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j6 : RescueFiniteLocalCheck 35 6 := by
  have ht : rescueRatTime 35 6 = (183 / 187 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (183 / 187 : ℚ) ≤ (8257673 / 8686972 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j7 : RescueFiniteLocalCheck 35 7 := by
  have ht : rescueRatTime 35 7 = (275 / 281 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (275 / 281 : ℚ) ≤ (18646741 / 19615932 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j8 : RescueFiniteLocalCheck 35 8 := by
  have ht : rescueRatTime 35 8 = (551 / 563 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (551 / 563 : ℚ) ≤ (74855353 / 78745212 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j9 : RescueFiniteLocalCheck 35 9 := by
  have ht : rescueRatTime 35 9 = (46 / 47 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (46 / 47 : ℚ) ≤ (2329 / 2450 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j10 : RescueFiniteLocalCheck 35 10 := by
  have ht : rescueRatTime 35 10 = (553 / 565 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (553 / 565 : ℚ) ≤ (10770511 / 11329956 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j11 : RescueFiniteLocalCheck 35 11 := by
  have ht : rescueRatTime 35 11 = (277 / 283 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (277 / 283 : ℚ) ≤ (18915853 / 19898172 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j12 : RescueFiniteLocalCheck 35 12 := by
  have ht : rescueRatTime 35 12 = (185 / 189 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (185 / 189 : ℚ) ≤ (8437081 / 8875132 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j13 : RescueFiniteLocalCheck 35 13 := by
  have ht : rescueRatTime 35 13 = (139 / 142 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (139 / 142 : ℚ) ≤ (4762783 / 5010012 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j14 : RescueFiniteLocalCheck 35 14 := by
  have ht : rescueRatTime 35 14 = (557 / 569 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (557 / 569 : ℚ) ≤ (76475809 / 80444700 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j15 : RescueFiniteLocalCheck 35 15 := by
  have ht : rescueRatTime 35 15 = (93 / 95 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (93 / 95 : ℚ) ≤ (2131877 / 2242492 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j16 : RescueFiniteLocalCheck 35 16 := by
  have ht : rescueRatTime 35 16 = (559 / 571 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (559 / 571 : ℚ) ≤ (1571833 / 1653372 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j17 : RescueFiniteLocalCheck 35 17 := by
  have ht : rescueRatTime 35 17 = (140 / 143 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (140 / 143 : ℚ) ≤ (43132 / 45369 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d35_j18 : RescueFiniteLocalCheck 35 18 := by
  have ht : rescueRatTime 35 18 = (187 / 191 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (187 / 191 : ℚ) ≤ (8618417 / 9065308 : ℚ)
  decide +kernel

theorem rescue_finite_local_d35 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 18) :
    RescueFiniteLocalCheck 35 j := by
  interval_cases j
  · exact rescue_finite_local_d35_j2
  · exact rescue_finite_local_d35_j3
  · exact rescue_finite_local_d35_j4
  · exact rescue_finite_local_d35_j5
  · exact rescue_finite_local_d35_j6
  · exact rescue_finite_local_d35_j7
  · exact rescue_finite_local_d35_j8
  · exact rescue_finite_local_d35_j9
  · exact rescue_finite_local_d35_j10
  · exact rescue_finite_local_d35_j11
  · exact rescue_finite_local_d35_j12
  · exact rescue_finite_local_d35_j13
  · exact rescue_finite_local_d35_j14
  · exact rescue_finite_local_d35_j15
  · exact rescue_finite_local_d35_j16
  · exact rescue_finite_local_d35_j17
  · exact rescue_finite_local_d35_j18
end PoissonReserve.R019
