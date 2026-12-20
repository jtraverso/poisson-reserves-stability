module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j2 : RescueFiniteLocalCheck 41 2 := by
  have ht : rescueRatTime 41 2 = (3044 / 3101 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3044 / 3101 : ℚ) ≤ (142333972 / 149604903 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j3 : RescueFiniteLocalCheck 41 3 := by
  have ht : rescueRatTime 41 3 = (1016 / 1035 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1016 / 1035 : ℚ) ≤ (31712141 / 33331886 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j4 : RescueFiniteLocalCheck 41 4 := by
  have ht : rescueRatTime 41 4 = (3052 / 3109 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3052 / 3109 : ℚ) ≤ (20439397 / 21483225 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j5 : RescueFiniteLocalCheck 41 5 := by
  have ht : rescueRatTime 41 5 = (3056 / 3113 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3056 / 3113 : ℚ) ≤ (40984973 / 43077762 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j6 : RescueFiniteLocalCheck 41 6 := by
  have ht : rescueRatTime 41 6 = (1020 / 1039 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1020 / 1039 : ℚ) ≤ (15979946 / 16795807 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j7 : RescueFiniteLocalCheck 41 7 := by
  have ht : rescueRatTime 41 7 = (3064 / 3121 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3064 / 3121 : ℚ) ≤ (288384209 / 303105726 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j8 : RescueFiniteLocalCheck 41 8 := by
  have ht : rescueRatTime 41 8 = (3068 / 3125 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3068 / 3125 : ℚ) ≤ (144565177 / 151943967 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j9 : RescueFiniteLocalCheck 41 9 := by
  have ht : rescueRatTime 41 9 = (1024 / 1043 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1024 / 1043 : ℚ) ≤ (32208607 / 33852350 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j10 : RescueFiniteLocalCheck 41 10 := by
  have ht : rescueRatTime 41 10 = (3076 / 3133 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3076 / 3133 : ℚ) ≤ (145312768 / 152727687 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j11 : RescueFiniteLocalCheck 41 11 := by
  have ht : rescueRatTime 41 11 = (3080 / 3137 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3080 / 3137 : ℚ) ≤ (41624939 / 43748658 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j12 : RescueFiniteLocalCheck 41 12 := by
  have ht : rescueRatTime 41 12 = (1028 / 1047 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1028 / 1047 : ℚ) ≤ (331207 / 348103 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j13 : RescueFiniteLocalCheck 41 13 := by
  have ht : rescueRatTime 41 13 = (3088 / 3145 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3088 / 3145 : ℚ) ≤ (292875539 / 307814094 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j14 : RescueFiniteLocalCheck 41 14 := by
  have ht : rescueRatTime 41 14 = (3092 / 3149 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3092 / 3149 : ℚ) ≤ (146813734 / 154301175 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j15 : RescueFiniteLocalCheck 41 15 := by
  have ht : rescueRatTime 41 15 = (1032 / 1051 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1032 / 1051 : ℚ) ≤ (32708929 / 34376846 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j16 : RescueFiniteLocalCheck 41 16 := by
  have ht : rescueRatTime 41 16 = (3100 / 3157 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3100 / 3157 : ℚ) ≤ (147567109 / 155090943 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j17 : RescueFiniteLocalCheck 41 17 := by
  have ht : rescueRatTime 41 17 = (3104 / 3161 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3104 / 3161 : ℚ) ≤ (295889039 / 310973166 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j18 : RescueFiniteLocalCheck 41 18 := by
  have ht : rescueRatTime 41 18 = (1036 / 1055 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (1036 / 1055 : ℚ) ≤ (2354324 / 2474329 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j19 : RescueFiniteLocalCheck 41 19 := by
  have ht : rescueRatTime 41 19 = (3112 / 3169 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (3112 / 3169 : ℚ) ≤ (42485939 / 44651250 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d41_j20 : RescueFiniteLocalCheck 41 20 := by
  have ht : rescueRatTime 41 20 = (164 / 167 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (164 / 167 : ℚ) ≤ (412963 / 434007 : ℚ)
  decide +kernel

theorem rescue_finite_local_d41 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 20) :
    RescueFiniteLocalCheck 41 j := by
  interval_cases j
  · exact rescue_finite_local_d41_j2
  · exact rescue_finite_local_d41_j3
  · exact rescue_finite_local_d41_j4
  · exact rescue_finite_local_d41_j5
  · exact rescue_finite_local_d41_j6
  · exact rescue_finite_local_d41_j7
  · exact rescue_finite_local_d41_j8
  · exact rescue_finite_local_d41_j9
  · exact rescue_finite_local_d41_j10
  · exact rescue_finite_local_d41_j11
  · exact rescue_finite_local_d41_j12
  · exact rescue_finite_local_d41_j13
  · exact rescue_finite_local_d41_j14
  · exact rescue_finite_local_d41_j15
  · exact rescue_finite_local_d41_j16
  · exact rescue_finite_local_d41_j17
  · exact rescue_finite_local_d41_j18
  · exact rescue_finite_local_d41_j19
  · exact rescue_finite_local_d41_j20
end PoissonReserve.R019
