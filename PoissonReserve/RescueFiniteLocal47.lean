module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j2 : RescueFiniteLocalCheck 47 2 := by
  have ht : rescueRatTime 47 2 = (2026 / 2059 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2026 / 2059 : ℚ) ≤ (125783729 / 132120576 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j3 : RescueFiniteLocalCheck 47 3 := by
  have ht : rescueRatTime 47 3 = (676 / 687 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (676 / 687 : ℚ) ≤ (7001671 / 7354375 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j4 : RescueFiniteLocalCheck 47 4 := by
  have ht : rescueRatTime 47 4 = (2030 / 2063 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2030 / 2063 : ℚ) ≤ (4509881 / 4737042 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j5 : RescueFiniteLocalCheck 47 5 := by
  have ht : rescueRatTime 47 5 = (2032 / 2065 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2032 / 2065 : ℚ) ≤ (126523499 / 132895854 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j6 : RescueFiniteLocalCheck 47 6 := by
  have ht : rescueRatTime 47 6 = (678 / 689 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (678 / 689 : ℚ) ≤ (14085619 / 14794976 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j7 : RescueFiniteLocalCheck 47 7 := by
  have ht : rescueRatTime 47 7 = (2036 / 2069 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2036 / 2069 : ℚ) ≤ (9072706 / 9529569 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j8 : RescueFiniteLocalCheck 47 8 := by
  have ht : rescueRatTime 47 8 = (2038 / 2071 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2038 / 2071 : ℚ) ≤ (63632719 / 66836700 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j9 : RescueFiniteLocalCheck 47 9 := by
  have ht : rescueRatTime 47 9 = (680 / 691 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (680 / 691 : ℚ) ≤ (14168137 / 14881454 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j10 : RescueFiniteLocalCheck 47 10 := by
  have ht : rescueRatTime 47 10 = (2042 / 2075 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2042 / 2075 : ℚ) ≤ (127761269 / 134193024 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j11 : RescueFiniteLocalCheck 47 11 := by
  have ht : rescueRatTime 47 11 = (2044 / 2077 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2044 / 2077 : ℚ) ≤ (9143539 / 9603801 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j12 : RescueFiniteLocalCheck 47 12 := by
  have ht : rescueRatTime 47 12 = (62 / 63 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (62 / 63 : ℚ) ≤ (14722 / 15463 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j13 : RescueFiniteLocalCheck 47 13 := by
  have ht : rescueRatTime 47 13 = (2048 / 2081 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2048 / 2081 : ℚ) ≤ (128506823 / 134974350 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j14 : RescueFiniteLocalCheck 47 14 := by
  have ht : rescueRatTime 47 14 = (2050 / 2083 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2050 / 2083 : ℚ) ≤ (18393689 / 19319328 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j15 : RescueFiniteLocalCheck 47 15 := by
  have ht : rescueRatTime 47 15 = (684 / 695 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (684 / 695 : ℚ) ≤ (7166948 / 7527583 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j16 : RescueFiniteLocalCheck 47 16 := by
  have ht : rescueRatTime 47 16 = (2054 / 2087 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2054 / 2087 : ℚ) ≤ (64627273 / 67878972 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j17 : RescueFiniteLocalCheck 47 17 := by
  have ht : rescueRatTime 47 17 = (2056 / 2089 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2056 / 2089 : ℚ) ≤ (129504269 / 136019646 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j18 : RescueFiniteLocalCheck 47 18 := by
  have ht : rescueRatTime 47 18 = (686 / 697 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (686 / 697 : ℚ) ≤ (2059591 / 2163200 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j19 : RescueFiniteLocalCheck 47 19 := by
  have ht : rescueRatTime 47 19 = (2060 / 2093 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2060 / 2093 : ℚ) ≤ (65002219 / 68271903 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j20 : RescueFiniteLocalCheck 47 20 := by
  have ht : rescueRatTime 47 20 = (2062 / 2095 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2062 / 2095 : ℚ) ≤ (32563721 / 34201566 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j21 : RescueFiniteLocalCheck 47 21 := by
  have ht : rescueRatTime 47 21 = (688 / 699 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (688 / 699 : ℚ) ≤ (295931 / 310814 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d47_j22 : RescueFiniteLocalCheck 47 22 := by
  have ht : rescueRatTime 47 22 = (2066 / 2099 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2066 / 2099 : ℚ) ≤ (130756499 / 137331936 : ℚ)
  decide +kernel

theorem rescue_finite_local_d47 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 22) :
    RescueFiniteLocalCheck 47 j := by
  interval_cases j
  · exact rescue_finite_local_d47_j2
  · exact rescue_finite_local_d47_j3
  · exact rescue_finite_local_d47_j4
  · exact rescue_finite_local_d47_j5
  · exact rescue_finite_local_d47_j6
  · exact rescue_finite_local_d47_j7
  · exact rescue_finite_local_d47_j8
  · exact rescue_finite_local_d47_j9
  · exact rescue_finite_local_d47_j10
  · exact rescue_finite_local_d47_j11
  · exact rescue_finite_local_d47_j12
  · exact rescue_finite_local_d47_j13
  · exact rescue_finite_local_d47_j14
  · exact rescue_finite_local_d47_j15
  · exact rescue_finite_local_d47_j16
  · exact rescue_finite_local_d47_j17
  · exact rescue_finite_local_d47_j18
  · exact rescue_finite_local_d47_j19
  · exact rescue_finite_local_d47_j20
  · exact rescue_finite_local_d47_j21
  · exact rescue_finite_local_d47_j22
end PoissonReserve.R019
