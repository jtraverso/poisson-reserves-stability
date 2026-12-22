module

public import PoissonReserve.Paper1.BridgeRayAssembly
public import PoissonReserve.Paper1.BridgeRayData.S02
public import PoissonReserve.Paper1.BridgeRayData.S03
public import PoissonReserve.Paper1.BridgeRayData.S04
public import PoissonReserve.Paper1.BridgeRayData.S05
public import PoissonReserve.Paper1.BridgeRayData.S06
public import PoissonReserve.Paper1.BridgeRayData.S07
public import PoissonReserve.Paper1.BridgeRayData.S08
public import PoissonReserve.Paper1.BridgeRayData.S09
public import PoissonReserve.Paper1.BridgeRayData.S10
public import PoissonReserve.Paper1.BridgeRayData.S11
public import PoissonReserve.Paper1.BridgeRayData.S12
public import PoissonReserve.Paper1.BridgeRayData.S13
public import PoissonReserve.Paper1.BridgeRayData.S14
public import PoissonReserve.Paper1.BridgeRayData.S15
public import PoissonReserve.Paper1.BridgeRayData.S16
public import PoissonReserve.Paper1.BridgeRayData.S17
public import PoissonReserve.Paper1.BridgeRayData.S18
public import PoissonReserve.Paper1.BridgeRayData.S19
public import PoissonReserve.Paper1.BridgeRayData.S20
public import PoissonReserve.Paper1.BridgeRayData.S21
public import PoissonReserve.Paper1.BridgeRayData.S22
public import PoissonReserve.Paper1.BridgeRayData.S23
public import PoissonReserve.Paper1.BridgeRayData.S24
public import PoissonReserve.Paper1.BridgeRayData.S25
public import PoissonReserve.Paper1.BridgeRayData.S26
public import PoissonReserve.Paper1.BridgeRayData.S27
public import PoissonReserve.Paper1.BridgeRayData.S28
public import PoissonReserve.Paper1.BridgeRayData.S29
public import PoissonReserve.Paper1.BridgeRayData.S30
public import PoissonReserve.Paper1.BridgeRayData.S31
public import PoissonReserve.Paper1.BridgeRayData.S32
public import PoissonReserve.Paper1.BridgeRayData.S33
public import PoissonReserve.Paper1.BridgeRayData.S34
public import PoissonReserve.Paper1.BridgeRayData.S35
public import PoissonReserve.Paper1.BridgeRayData.S36
public import PoissonReserve.Paper1.BridgeRayData.S37
public import PoissonReserve.Paper1.BridgeRayData.S38
public import PoissonReserve.Paper1.BridgeRayData.S39
public import PoissonReserve.Paper1.BridgeRayData.S40
public import PoissonReserve.Paper1.BridgeRayData.S41
public import PoissonReserve.Paper1.BridgeRayData.S42
public import PoissonReserve.Paper1.BridgeRayData.S43
public import PoissonReserve.Paper1.BridgeRayData.S44
public import PoissonReserve.Paper1.BridgeRayData.S45
public import PoissonReserve.Paper1.BridgeRayData.S46
public import PoissonReserve.Paper1.BridgeRayData.S47
public import PoissonReserve.Paper1.BridgeRayBridge
public import PoissonReserve.Paper1.BridgeAssembly27

/-!
# P6: the bridge above the ray, all sizes `2 ≤ s < 48`

`rayData s` collects the generated certificates (`BridgeRayData.S02` … `S47`), all accepted by
`sizeOk` (`rayData_ok`). For `s ≥ 11` every admissible bank is above the ray (`rayDR_min`), so the
bridge obligations hold there for every bank; for `s ≤ 10` they hold for `d ≥ rayDR s j`.
What remains is `FiniteBridge`: sizes `s ≤ 10` and banks below the ray.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1.RayCert
open PoissonReserve.Paper1 R019 R020

def rayData : ℕ → List (List (List ℕ)) × List ℕ × List ℕ × List ℕ
  | 2 => (cert02, pwW02, pwO02, dR02)
  | 3 => (cert03, pwW03, pwO03, dR03)
  | 4 => (cert04, pwW04, pwO04, dR04)
  | 5 => (cert05, pwW05, pwO05, dR05)
  | 6 => (cert06, pwW06, pwO06, dR06)
  | 7 => (cert07, pwW07, pwO07, dR07)
  | 8 => (cert08, pwW08, pwO08, dR08)
  | 9 => (cert09, pwW09, pwO09, dR09)
  | 10 => (cert10, pwW10, pwO10, dR10)
  | 11 => (cert11, pwW11, pwO11, dR11)
  | 12 => (cert12, pwW12, pwO12, dR12)
  | 13 => (cert13, pwW13, pwO13, dR13)
  | 14 => (cert14, pwW14, pwO14, dR14)
  | 15 => (cert15, pwW15, pwO15, dR15)
  | 16 => (cert16, pwW16, pwO16, dR16)
  | 17 => (cert17, pwW17, pwO17, dR17)
  | 18 => (cert18, pwW18, pwO18, dR18)
  | 19 => (cert19, pwW19, pwO19, dR19)
  | 20 => (cert20, pwW20, pwO20, dR20)
  | 21 => (cert21, pwW21, pwO21, dR21)
  | 22 => (cert22, pwW22, pwO22, dR22)
  | 23 => (cert23, pwW23, pwO23, dR23)
  | 24 => (cert24, pwW24, pwO24, dR24)
  | 25 => (cert25, pwW25, pwO25, dR25)
  | 26 => (cert26, pwW26, pwO26, dR26)
  | 27 => (cert27, pwW27, pwO27, dR27)
  | 28 => (cert28, pwW28, pwO28, dR28)
  | 29 => (cert29, pwW29, pwO29, dR29)
  | 30 => (cert30, pwW30, pwO30, dR30)
  | 31 => (cert31, pwW31, pwO31, dR31)
  | 32 => (cert32, pwW32, pwO32, dR32)
  | 33 => (cert33, pwW33, pwO33, dR33)
  | 34 => (cert34, pwW34, pwO34, dR34)
  | 35 => (cert35, pwW35, pwO35, dR35)
  | 36 => (cert36, pwW36, pwO36, dR36)
  | 37 => (cert37, pwW37, pwO37, dR37)
  | 38 => (cert38, pwW38, pwO38, dR38)
  | 39 => (cert39, pwW39, pwO39, dR39)
  | 40 => (cert40, pwW40, pwO40, dR40)
  | 41 => (cert41, pwW41, pwO41, dR41)
  | 42 => (cert42, pwW42, pwO42, dR42)
  | 43 => (cert43, pwW43, pwO43, dR43)
  | 44 => (cert44, pwW44, pwO44, dR44)
  | 45 => (cert45, pwW45, pwO45, dR45)
  | 46 => (cert46, pwW46, pwO46, dR46)
  | 47 => (cert47, pwW47, pwO47, dR47)
  | _ => ([], [], [], [])

/-- The ray bank of size `s` and degree `j`. -/
def rayDR (s j : ℕ) : ℕ := (rayData s).2.2.2.getD (j - 2) 0

theorem rayData_ok (s : ℕ) (h2 : 2 ≤ s) (h48 : s < 48) :
    sizeOk Prices.linesOne s (rayData s).1 (rayData s).2.1 (rayData s).2.2.1 (rayData s).2.2.2 = true := by
  interval_cases s
  exacts [size02_ok, size03_ok, size04_ok, size05_ok, size06_ok, size07_ok, size08_ok, size09_ok, size10_ok, size11_ok, size12_ok, size13_ok, size14_ok, size15_ok, size16_ok, size17_ok, size18_ok, size19_ok, size20_ok, size21_ok, size22_ok, size23_ok, size24_ok, size25_ok, size26_ok, size27_ok, size28_ok, size29_ok, size30_ok, size31_ok, size32_ok, size33_ok, size34_ok, size35_ok, size36_ok, size37_ok, size38_ok, size39_ok, size40_ok, size41_ok, size42_ok, size43_ok, size44_ok, size45_ok, size46_ok, size47_ok]

theorem dR11_min : (List.range (21)).all (fun k => decide (dR11.getD k 0 ≤ dminOdd 11 (k + 2))) = true := by
  decide +kernel
theorem dR12_min : (List.range (23)).all (fun k => decide (dR12.getD k 0 ≤ dminOdd 12 (k + 2))) = true := by
  decide +kernel
theorem dR13_min : (List.range (25)).all (fun k => decide (dR13.getD k 0 ≤ dminOdd 13 (k + 2))) = true := by
  decide +kernel
theorem dR14_min : (List.range (27)).all (fun k => decide (dR14.getD k 0 ≤ dminOdd 14 (k + 2))) = true := by
  decide +kernel
theorem dR15_min : (List.range (29)).all (fun k => decide (dR15.getD k 0 ≤ dminOdd 15 (k + 2))) = true := by
  decide +kernel
theorem dR16_min : (List.range (31)).all (fun k => decide (dR16.getD k 0 ≤ dminOdd 16 (k + 2))) = true := by
  decide +kernel
theorem dR17_min : (List.range (33)).all (fun k => decide (dR17.getD k 0 ≤ dminOdd 17 (k + 2))) = true := by
  decide +kernel
theorem dR18_min : (List.range (35)).all (fun k => decide (dR18.getD k 0 ≤ dminOdd 18 (k + 2))) = true := by
  decide +kernel
theorem dR19_min : (List.range (37)).all (fun k => decide (dR19.getD k 0 ≤ dminOdd 19 (k + 2))) = true := by
  decide +kernel
theorem dR20_min : (List.range (39)).all (fun k => decide (dR20.getD k 0 ≤ dminOdd 20 (k + 2))) = true := by
  decide +kernel
theorem dR21_min : (List.range (41)).all (fun k => decide (dR21.getD k 0 ≤ dminOdd 21 (k + 2))) = true := by
  decide +kernel
theorem dR22_min : (List.range (43)).all (fun k => decide (dR22.getD k 0 ≤ dminOdd 22 (k + 2))) = true := by
  decide +kernel
theorem dR23_min : (List.range (45)).all (fun k => decide (dR23.getD k 0 ≤ dminOdd 23 (k + 2))) = true := by
  decide +kernel
theorem dR24_min : (List.range (47)).all (fun k => decide (dR24.getD k 0 ≤ dminOdd 24 (k + 2))) = true := by
  decide +kernel
theorem dR25_min : (List.range (49)).all (fun k => decide (dR25.getD k 0 ≤ dminOdd 25 (k + 2))) = true := by
  decide +kernel
theorem dR26_min : (List.range (51)).all (fun k => decide (dR26.getD k 0 ≤ dminOdd 26 (k + 2))) = true := by
  decide +kernel
theorem dR27_min : (List.range (53)).all (fun k => decide (dR27.getD k 0 ≤ dminOdd 27 (k + 2))) = true := by
  decide +kernel
theorem dR28_min : (List.range (55)).all (fun k => decide (dR28.getD k 0 ≤ dminOdd 28 (k + 2))) = true := by
  decide +kernel
theorem dR29_min : (List.range (57)).all (fun k => decide (dR29.getD k 0 ≤ dminOdd 29 (k + 2))) = true := by
  decide +kernel
theorem dR30_min : (List.range (59)).all (fun k => decide (dR30.getD k 0 ≤ dminOdd 30 (k + 2))) = true := by
  decide +kernel
theorem dR31_min : (List.range (61)).all (fun k => decide (dR31.getD k 0 ≤ dminOdd 31 (k + 2))) = true := by
  decide +kernel
theorem dR32_min : (List.range (63)).all (fun k => decide (dR32.getD k 0 ≤ dminOdd 32 (k + 2))) = true := by
  decide +kernel
theorem dR33_min : (List.range (65)).all (fun k => decide (dR33.getD k 0 ≤ dminOdd 33 (k + 2))) = true := by
  decide +kernel
theorem dR34_min : (List.range (67)).all (fun k => decide (dR34.getD k 0 ≤ dminOdd 34 (k + 2))) = true := by
  decide +kernel
theorem dR35_min : (List.range (69)).all (fun k => decide (dR35.getD k 0 ≤ dminOdd 35 (k + 2))) = true := by
  decide +kernel
theorem dR36_min : (List.range (71)).all (fun k => decide (dR36.getD k 0 ≤ dminOdd 36 (k + 2))) = true := by
  decide +kernel
theorem dR37_min : (List.range (73)).all (fun k => decide (dR37.getD k 0 ≤ dminOdd 37 (k + 2))) = true := by
  decide +kernel
theorem dR38_min : (List.range (75)).all (fun k => decide (dR38.getD k 0 ≤ dminOdd 38 (k + 2))) = true := by
  decide +kernel
theorem dR39_min : (List.range (77)).all (fun k => decide (dR39.getD k 0 ≤ dminOdd 39 (k + 2))) = true := by
  decide +kernel
theorem dR40_min : (List.range (79)).all (fun k => decide (dR40.getD k 0 ≤ dminOdd 40 (k + 2))) = true := by
  decide +kernel
theorem dR41_min : (List.range (81)).all (fun k => decide (dR41.getD k 0 ≤ dminOdd 41 (k + 2))) = true := by
  decide +kernel
theorem dR42_min : (List.range (83)).all (fun k => decide (dR42.getD k 0 ≤ dminOdd 42 (k + 2))) = true := by
  decide +kernel
theorem dR43_min : (List.range (85)).all (fun k => decide (dR43.getD k 0 ≤ dminOdd 43 (k + 2))) = true := by
  decide +kernel
theorem dR44_min : (List.range (87)).all (fun k => decide (dR44.getD k 0 ≤ dminOdd 44 (k + 2))) = true := by
  decide +kernel
theorem dR45_min : (List.range (89)).all (fun k => decide (dR45.getD k 0 ≤ dminOdd 45 (k + 2))) = true := by
  decide +kernel
theorem dR46_min : (List.range (91)).all (fun k => decide (dR46.getD k 0 ≤ dminOdd 46 (k + 2))) = true := by
  decide +kernel
theorem dR47_min : (List.range (93)).all (fun k => decide (dR47.getD k 0 ≤ dminOdd 47 (k + 2))) = true := by
  decide +kernel

theorem rayDR_min (s : ℕ) (h11 : 11 ≤ s) (h48 : s < 48) (j : ℕ) (hj2 : 2 ≤ j) (hjs : j ≤ 2 * s) :
    rayDR s j ≤ dminOdd s j := by
  have h : (List.range (2 * s - 1)).all (fun k => decide ((rayData s).2.2.2.getD k 0 ≤ dminOdd s (k + 2))) = true := by
    interval_cases s
    exacts [dR11_min, dR12_min, dR13_min, dR14_min, dR15_min, dR16_min, dR17_min, dR18_min, dR19_min, dR20_min, dR21_min, dR22_min, dR23_min, dR24_min, dR25_min, dR26_min, dR27_min, dR28_min, dR29_min, dR30_min, dR31_min, dR32_min, dR33_min, dR34_min, dR35_min, dR36_min, dR37_min, dR38_min, dR39_min, dR40_min, dR41_min, dR42_min, dR43_min, dR44_min, dR45_min, dR46_min, dR47_min]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h (j - 2) (by omega)
  rwa [show j - 2 + 2 = j by omega] at this

/-- The bridge rows left to the finite reader: sizes `s ≤ 10` with banks below the ray, and `s = 1`. -/
def FiniteBridge.{u} : Prop :=
  (∀ (E B R : Type u) [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (d j : ℕ),
    Fintype.card B ≤ 10 → 5 ≤ d → d % 2 = 1 → ¬(Fintype.card B = 2 ∧ d = 7) →
    7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → j + 2 * Fintype.card B ≤ d + 1 →
    (Fintype.card B = 1 ∨ d < rayDR (Fintype.card B) j) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ U : ℝ, AuxiliaryBound net.toPhysicalIncidence (rescueRefinedTime d j t) j U ∧
      gateAwareCost d j t * U ≤ degreeProfile ((1147 / 12500 : ℝ) / Fintype.card B) j) ∧
  (∀ (E B R : Type u) [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (d j : ℕ),
    Fintype.card B ≤ 10 → 5 ≤ d → d % 2 = 1 → ¬(Fintype.card B = 2 ∧ d = 7) →
    7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → j + 2 * Fintype.card B ≤ d + 1 →
    (Fintype.card B = 1 ∨ d < rayDR (Fintype.card B) j) →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
    ∃ U : ℝ, 0 ≤ U ∧ AuxiliaryBound net.toPhysicalIncidence (h * repairEta d j) j U ∧
      gateAwareCost d j 0 * U ≤ degreeProfile ((1147 / 12500 : ℝ) / Fintype.card B) j)

theorem bridge_of_finite.{u} (hf : FiniteBridge.{u}) :
    BridgeRescue27.{u} (1147 / 12500) ∧ BridgeRedirection27.{u} (1147 / 12500) := by
  refine ⟨?_, ?_⟩
  · intro E B R _ _ _ _ _ _ net d j hs hd hodd h27 h7 hj2 hjs hph hrk t ht0 ht1
    by_cases hfin : Fintype.card B ≤ 10 ∧ (Fintype.card B = 1 ∨ d < rayDR (Fintype.card B) j)
    · exact hf.1 E B R net d j hfin.1 hd hodd h27 h7 hj2 hjs hph hrk hfin.2 t ht0 ht1
    · have hs1 : 2 ≤ Fintype.card B := by
        rcases Nat.lt_or_ge (Fintype.card B) 2 with h | h
        · exact absurd ⟨by omega, Or.inl (by omega)⟩ hfin
        · exact h
      have hray : rayDR (Fintype.card B) j ≤ d := by
        by_cases h10 : Fintype.card B ≤ 10
        · exact Nat.le_of_not_lt fun hlt => hfin ⟨h10, Or.inr hlt⟩
        · have h13 : 13 ≤ d := by omega
          exact (rayDR_min _ (by omega) hs j hj2 hjs).trans (le_of_dminOdd _ j d h13 hodd h7 hrk)
      have hok := rayData_ok _ hs1 hs
      exact ray_rescue _ (by omega) _ _ _ _ hok net rfl d j hj2 hjs hray t ht0 ht1
  · intro E B R _ _ _ _ _ _ net d j hs hd hodd h27 h7 hj2 hjs hph hrk h h0 h1
    by_cases hfin : Fintype.card B ≤ 10 ∧ (Fintype.card B = 1 ∨ d < rayDR (Fintype.card B) j)
    · exact hf.2 E B R net d j hfin.1 hd hodd h27 h7 hj2 hjs hph hrk hfin.2 h h0 h1
    · have hs1 : 2 ≤ Fintype.card B := by
        rcases Nat.lt_or_ge (Fintype.card B) 2 with h | h
        · exact absurd ⟨by omega, Or.inl (by omega)⟩ hfin
        · exact h
      have hray : rayDR (Fintype.card B) j ≤ d := by
        by_cases h10 : Fintype.card B ≤ 10
        · exact Nat.le_of_not_lt fun hlt => hfin ⟨h10, Or.inr hlt⟩
        · have h13 : 13 ≤ d := by omega
          exact (rayDR_min _ (by omega) hs j hj2 hjs).trans (le_of_dminOdd _ j d h13 hodd h7 hrk)
      have hok := rayData_ok _ hs1 hs
      exact ray_redirection _ (by omega) _ _ _ _ hok net rfl d j hj2 hjs hray h h0 h1

/-- **Paper 1 from the warm obligation and the finite bridge rows.** -/
theorem paper1_of_warm_and_finite.{u} (hw : WarmObligation.{u} paper1Target)
    (hf : FiniteBridge.{u}) (h27r : Rescue27.{u} (1147 / 12500))
    (h27d : Redirection27.{u} (1147 / 12500)) :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ :=
  paper1_of_warm_bridge27 hw (bridge_of_finite hf).1 (bridge_of_finite hf).2 h27r h27d

end PoissonReserve.Paper1.RayCert
