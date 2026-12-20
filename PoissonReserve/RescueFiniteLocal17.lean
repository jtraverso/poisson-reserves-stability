module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d17_j2 : RescueFiniteLocalCheck 17 2 := by
  have ht : rescueRatTime 17 2 = (452 / 473 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (452 / 473 : ℚ) ≤ (3229558 / 3420207 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d17_j3 : RescueFiniteLocalCheck 17 3 := by
  have ht : rescueRatTime 17 3 = (152 / 159 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (152 / 159 : ℚ) ≤ (730133 / 773150 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d17_j4 : RescueFiniteLocalCheck 17 4 := by
  have ht : rescueRatTime 17 4 = (460 / 481 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (460 / 481 : ℚ) ≤ (3342121 / 3538647 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d17_j5 : RescueFiniteLocalCheck 17 5 := by
  have ht : rescueRatTime 17 5 = (464 / 485 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (464 / 485 : ℚ) ≤ (6798251 / 7197246 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d17_j6 : RescueFiniteLocalCheck 17 6 := by
  have ht : rescueRatTime 17 6 = (156 / 163 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (156 / 163 : ℚ) ≤ (384068 / 406567 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d17_j7 : RescueFiniteLocalCheck 17 7 := by
  have ht : rescueRatTime 17 7 = (472 / 493 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (472 / 493 : ℚ) ≤ (7029161 / 7440174 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d17_j8 : RescueFiniteLocalCheck 17 8 := by
  have ht : rescueRatTime 17 8 = (68 / 71 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (68 / 71 : ℚ) ≤ (10417 / 11025 : ℚ)
  decide +kernel

theorem rescue_finite_local_d17 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 8) :
    RescueFiniteLocalCheck 17 j := by
  interval_cases j
  · exact rescue_finite_local_d17_j2
  · exact rescue_finite_local_d17_j3
  · exact rescue_finite_local_d17_j4
  · exact rescue_finite_local_d17_j5
  · exact rescue_finite_local_d17_j6
  · exact rescue_finite_local_d17_j7
  · exact rescue_finite_local_d17_j8
end PoissonReserve.R019
