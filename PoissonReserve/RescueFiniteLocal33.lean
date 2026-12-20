module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j2 : RescueFiniteLocalCheck 33 2 := by
  have ht : rescueRatTime 33 2 = (1924 / 1969 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1924 / 1969 : ℚ) ≤ (57139546 / 60135327 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j3 : RescueFiniteLocalCheck 33 3 := by
  have ht : rescueRatTime 33 3 = (1928 / 1973 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1928 / 1973 : ℚ) ≤ (114748973 / 120763566 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j4 : RescueFiniteLocalCheck 33 4 := by
  have ht : rescueRatTime 33 4 = (644 / 659 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (644 / 659 : ℚ) ≤ (914443 / 962361 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j5 : RescueFiniteLocalCheck 33 5 := by
  have ht : rescueRatTime 33 5 = (1936 / 1981 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1936 / 1981 : ℚ) ≤ (115691627 / 121752414 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j6 : RescueFiniteLocalCheck 33 6 := by
  have ht : rescueRatTime 33 6 = (388 / 397 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (388 / 397 : ℚ) ≤ (2323288 / 2444967 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j7 : RescueFiniteLocalCheck 33 7 := by
  have ht : rescueRatTime 33 7 = (216 / 221 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (216 / 221 : ℚ) ≤ (205711 / 216482 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j8 : RescueFiniteLocalCheck 33 8 := by
  have ht : rescueRatTime 33 8 = (1948 / 1993 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1948 / 1993 : ℚ) ≤ (58556419 / 61621623 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j9 : RescueFiniteLocalCheck 33 9 := by
  have ht : rescueRatTime 33 9 = (1952 / 1997 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1952 / 1997 : ℚ) ≤ (117588503 / 123742206 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j10 : RescueFiniteLocalCheck 33 10 := by
  have ht : rescueRatTime 33 10 = (652 / 667 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (652 / 667 : ℚ) ≤ (6559174 / 6902343 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j11 : RescueFiniteLocalCheck 33 11 := by
  have ht : rescueRatTime 33 11 = (392 / 401 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (392 / 401 : ℚ) ≤ (677387 / 712818 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j12 : RescueFiniteLocalCheck 33 12 := by
  have ht : rescueRatTime 33 12 = (1964 / 2009 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1964 / 2009 : ℚ) ≤ (59510641 / 62622567 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j13 : RescueFiniteLocalCheck 33 13 := by
  have ht : rescueRatTime 33 13 = (656 / 671 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (656 / 671 : ℚ) ≤ (13277867 / 13972014 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j14 : RescueFiniteLocalCheck 33 14 := by
  have ht : rescueRatTime 33 14 = (1972 / 2017 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1972 / 2017 : ℚ) ≤ (8570092 / 9018009 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j15 : RescueFiniteLocalCheck 33 15 := by
  have ht : rescueRatTime 33 15 = (1976 / 2021 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1976 / 2021 : ℚ) ≤ (120462737 / 126757134 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d33_j16 : RescueFiniteLocalCheck 33 16 := by
  have ht : rescueRatTime 33 16 = (44 / 45 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (44 / 45 : ℚ) ≤ (29863 / 31423 : ℚ)
  decide +kernel

theorem rescue_finite_local_d33 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 16) :
    RescueFiniteLocalCheck 33 j := by
  interval_cases j
  · exact rescue_finite_local_d33_j2
  · exact rescue_finite_local_d33_j3
  · exact rescue_finite_local_d33_j4
  · exact rescue_finite_local_d33_j5
  · exact rescue_finite_local_d33_j6
  · exact rescue_finite_local_d33_j7
  · exact rescue_finite_local_d33_j8
  · exact rescue_finite_local_d33_j9
  · exact rescue_finite_local_d33_j10
  · exact rescue_finite_local_d33_j11
  · exact rescue_finite_local_d33_j12
  · exact rescue_finite_local_d33_j13
  · exact rescue_finite_local_d33_j14
  · exact rescue_finite_local_d33_j15
  · exact rescue_finite_local_d33_j16
end PoissonReserve.R019
