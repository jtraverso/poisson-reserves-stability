module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d11_j2 : RescueFiniteLocalCheck 11 2 := by
  have ht : rescueRatTime 11 2 = (41 / 44 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (41 / 44 : ℚ) ≤ (436867 / 465948 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d11_j3 : RescueFiniteLocalCheck 11 3 := by
  have ht : rescueRatTime 11 3 = (14 / 15 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (14 / 15 : ℚ) ≤ (227 / 242 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d11_j4 : RescueFiniteLocalCheck 11 4 := by
  have ht : rescueRatTime 11 4 = (43 / 46 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (43 / 46 : ℚ) ≤ (478879 / 510300 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d11_j5 : RescueFiniteLocalCheck 11 5 := by
  have ht : rescueRatTime 11 5 = (44 / 47 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (44 / 47 : ℚ) ≤ (31288 / 33327 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d11_j6 : RescueFiniteLocalCheck 11 6 := by
  have ht : rescueRatTime 11 6 = (15 / 16 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (15 / 16 : ℚ) ≤ (58091 / 61852 : ℚ)
  decide +kernel

theorem rescue_finite_local_d11 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 6) :
    RescueFiniteLocalCheck 11 j := by
  interval_cases j
  · exact rescue_finite_local_d11_j2
  · exact rescue_finite_local_d11_j3
  · exact rescue_finite_local_d11_j4
  · exact rescue_finite_local_d11_j5
  · exact rescue_finite_local_d11_j6
end PoissonReserve.R019
