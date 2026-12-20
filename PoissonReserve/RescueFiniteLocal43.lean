module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j2 : RescueFiniteLocalCheck 43 2 := by
  have ht : rescueRatTime 43 2 = (841 / 856 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (841 / 856 : ℚ) ≤ (173671531 / 182498652 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j3 : RescueFiniteLocalCheck 43 3 := by
  have ht : rescueRatTime 43 3 = (842 / 857 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (842 / 857 : ℚ) ≤ (10880059 / 11432988 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j4 : RescueFiniteLocalCheck 43 4 := by
  have ht : rescueRatTime 43 4 = (281 / 286 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (281 / 286 : ℚ) ≤ (19387871 / 20373052 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j5 : RescueFiniteLocalCheck 43 5 := by
  have ht : rescueRatTime 43 5 = (844 / 859 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (844 / 859 : ℚ) ≤ (1561618 / 1640961 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j6 : RescueFiniteLocalCheck 43 6 := by
  have ht : rescueRatTime 43 6 = (169 / 172 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (169 / 172 : ℚ) ≤ (7012483 / 7368732 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j7 : RescueFiniteLocalCheck 43 7 := by
  have ht : rescueRatTime 43 7 = (282 / 287 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (282 / 287 : ℚ) ≤ (2440603 / 2564576 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j8 : RescueFiniteLocalCheck 43 8 := by
  have ht : rescueRatTime 43 8 = (847 / 862 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (847 / 862 : ℚ) ≤ (25162177 / 26440164 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j9 : RescueFiniteLocalCheck 43 9 := by
  have ht : rescueRatTime 43 9 = (848 / 863 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (848 / 863 : ℚ) ≤ (22068443 / 23189166 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j10 : RescueFiniteLocalCheck 43 10 := by
  have ht : rescueRatTime 43 10 = (283 / 288 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (283 / 288 : ℚ) ≤ (19662259 / 20660668 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j11 : RescueFiniteLocalCheck 43 11 := by
  have ht : rescueRatTime 43 11 = (170 / 173 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (170 / 173 : ℚ) ≤ (221717 / 232974 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j12 : RescueFiniteLocalCheck 43 12 := by
  have ht : rescueRatTime 43 12 = (851 / 866 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (851 / 866 : ℚ) ≤ (25398193 / 26687556 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j13 : RescueFiniteLocalCheck 43 13 := by
  have ht : rescueRatTime 43 13 = (284 / 289 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (284 / 289 : ℚ) ≤ (1237511 / 1300327 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j14 : RescueFiniteLocalCheck 43 14 := by
  have ht : rescueRatTime 43 14 = (853 / 868 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (853 / 868 : ℚ) ≤ (178616299 / 187681788 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j15 : RescueFiniteLocalCheck 43 15 := by
  have ht : rescueRatTime 43 15 = (854 / 869 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (854 / 869 : ℚ) ≤ (3196991 / 3359232 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j16 : RescueFiniteLocalCheck 43 16 := by
  have ht : rescueRatTime 43 16 = (57 / 58 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (57 / 58 : ℚ) ≤ (797543 / 838012 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j17 : RescueFiniteLocalCheck 43 17 := by
  have ht : rescueRatTime 43 17 = (856 / 871 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (856 / 871 : ℚ) ≤ (22482917 / 23623614 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j18 : RescueFiniteLocalCheck 43 18 := by
  have ht : rescueRatTime 43 18 = (857 / 872 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (857 / 872 : ℚ) ≤ (180279979 / 189425628 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j19 : RescueFiniteLocalCheck 43 19 := by
  have ht : rescueRatTime 43 19 = (286 / 291 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (286 / 291 : ℚ) ≤ (25609 / 26908 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j20 : RescueFiniteLocalCheck 43 20 := by
  have ht : rescueRatTime 43 20 = (859 / 874 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (859 / 874 : ℚ) ≤ (181114711 / 190300572 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j21 : RescueFiniteLocalCheck 43 21 := by
  have ht : rescueRatTime 43 21 = (172 / 175 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (172 / 175 : ℚ) ≤ (453832 / 476847 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d43_j22 : RescueFiniteLocalCheck 43 22 := by
  have ht : rescueRatTime 43 22 = (287 / 292 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (287 / 292 : ℚ) ≤ (2888117 / 3034564 : ℚ)
  decide +kernel

theorem rescue_finite_local_d43 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 22) :
    RescueFiniteLocalCheck 43 j := by
  interval_cases j
  · exact rescue_finite_local_d43_j2
  · exact rescue_finite_local_d43_j3
  · exact rescue_finite_local_d43_j4
  · exact rescue_finite_local_d43_j5
  · exact rescue_finite_local_d43_j6
  · exact rescue_finite_local_d43_j7
  · exact rescue_finite_local_d43_j8
  · exact rescue_finite_local_d43_j9
  · exact rescue_finite_local_d43_j10
  · exact rescue_finite_local_d43_j11
  · exact rescue_finite_local_d43_j12
  · exact rescue_finite_local_d43_j13
  · exact rescue_finite_local_d43_j14
  · exact rescue_finite_local_d43_j15
  · exact rescue_finite_local_d43_j16
  · exact rescue_finite_local_d43_j17
  · exact rescue_finite_local_d43_j18
  · exact rescue_finite_local_d43_j19
  · exact rescue_finite_local_d43_j20
  · exact rescue_finite_local_d43_j21
  · exact rescue_finite_local_d43_j22
end PoissonReserve.R019
