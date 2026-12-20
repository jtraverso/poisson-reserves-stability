module

public import PoissonReserve.RescueFiniteLocal
public import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace PoissonReserve.R019
open R018
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j2 : RescueFiniteLocalCheck 37 2 := by
  have ht : rescueRatTime 37 2 = (2452 / 2503 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2452 / 2503 : ℚ) ≤ (92554633 / 97338087 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j3 : RescueFiniteLocalCheck 37 3 := by
  have ht : rescueRatTime 37 3 = (2456 / 2507 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2456 / 2507 : ℚ) ≤ (185707157 / 195303150 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j4 : RescueFiniteLocalCheck 37 4 := by
  have ht : rescueRatTime 37 4 = (820 / 837 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (820 / 837 : ℚ) ≤ (10350334 / 10885063 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j5 : RescueFiniteLocalCheck 37 5 := by
  have ht : rescueRatTime 37 5 = (2464 / 2515 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2464 / 2515 : ℚ) ≤ (26700833 / 28080018 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j6 : RescueFiniteLocalCheck 37 6 := by
  have ht : rescueRatTime 37 6 = (2468 / 2519 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2468 / 2519 : ℚ) ≤ (93753307 / 98595063 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j7 : RescueFiniteLocalCheck 37 7 := by
  have ht : rescueRatTime 37 7 = (824 / 841 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (824 / 841 : ℚ) ≤ (2985847 / 3140018 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j8 : RescueFiniteLocalCheck 37 8 := by
  have ht : rescueRatTime 37 8 = (2476 / 2527 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2476 / 2527 : ℚ) ≤ (94355536 / 99226575 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j9 : RescueFiniteLocalCheck 37 9 := by
  have ht : rescueRatTime 37 9 = (2480 / 2531 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2480 / 2531 : ℚ) ≤ (189314747 / 199086174 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j10 : RescueFiniteLocalCheck 37 10 := by
  have ht : rescueRatTime 37 10 = (828 / 845 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (828 / 845 : ℚ) ≤ (10551077 / 11095567 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j11 : RescueFiniteLocalCheck 37 11 := by
  have ht : rescueRatTime 37 11 = (2488 / 2539 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2488 / 2539 : ℚ) ≤ (190524989 / 200355246 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j12 : RescueFiniteLocalCheck 37 12 := by
  have ht : rescueRatTime 37 12 = (2492 / 2543 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2492 / 2543 : ℚ) ≤ (13652254 / 14356521 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j13 : RescueFiniteLocalCheck 37 13 := by
  have ht : rescueRatTime 37 13 = (832 / 849 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (832 / 849 : ℚ) ≤ (21304343 / 22403150 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j14 : RescueFiniteLocalCheck 37 14 := by
  have ht : rescueRatTime 37 14 = (2500 / 2551 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2500 / 2551 : ℚ) ≤ (13739113 / 14447601 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j15 : RescueFiniteLocalCheck 37 15 := by
  have ht : rescueRatTime 37 15 = (2504 / 2555 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2504 / 2555 : ℚ) ≤ (192957041 / 202905486 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j16 : RescueFiniteLocalCheck 37 16 := by
  have ht : rescueRatTime 37 16 = (836 / 853 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (836 / 853 : ℚ) ≤ (10753748 / 11308087 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j17 : RescueFiniteLocalCheck 37 17 := by
  have ht : rescueRatTime 37 17 = (2512 / 2563 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (2512 / 2563 : ℚ) ≤ (194178851 / 204186654 : ℚ)
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_local_d37_j18 : RescueFiniteLocalCheck 37 18 := by
  have ht : rescueRatTime 37 18 = (148 / 151 : ℚ) := by
    norm_num [rescueRatTime, rescueRatGate, rescueRatSurvival, rescueRatHazard]
  unfold RescueFiniteLocalCheck
  rw [ht]
  change ∀ i l : PinType, ∀ o z y v q : Fin 3,
    IncidenceAdmissible i l o z y v q →
    conditionalIncidenceBudgetRat i l o z y v q (148 / 151 : ℚ) ≤ (337009 / 354375 : ℚ)
  decide +kernel

theorem rescue_finite_local_d37 (j : ℕ) (hj : 2 ≤ j) (hmax : j ≤ 18) :
    RescueFiniteLocalCheck 37 j := by
  interval_cases j
  · exact rescue_finite_local_d37_j2
  · exact rescue_finite_local_d37_j3
  · exact rescue_finite_local_d37_j4
  · exact rescue_finite_local_d37_j5
  · exact rescue_finite_local_d37_j6
  · exact rescue_finite_local_d37_j7
  · exact rescue_finite_local_d37_j8
  · exact rescue_finite_local_d37_j9
  · exact rescue_finite_local_d37_j10
  · exact rescue_finite_local_d37_j11
  · exact rescue_finite_local_d37_j12
  · exact rescue_finite_local_d37_j13
  · exact rescue_finite_local_d37_j14
  · exact rescue_finite_local_d37_j15
  · exact rescue_finite_local_d37_j16
  · exact rescue_finite_local_d37_j17
  · exact rescue_finite_local_d37_j18
end PoissonReserve.R019
