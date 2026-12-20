module

public import PoissonReserve.ConditionalRatios
public import Mathlib.Data.Nat.Factorial.Basic

/-!
The explicit local factor and its exact second ratios. This is algebra
over the displayed factor; identification of the factor with an inclusion
probability of the physical bank is not assumed here.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve.R018

def blockFactor (k l : ℕ) (h : ℝ) : ℝ :=
  (1 + h*l/(3-(k : ℝ))) / (Nat.descFactorial 3 k : ℝ)

def blockRatioOO (k l : ℕ) (h : ℝ) : ℝ :=
  blockFactor (k+2) l h * blockFactor k l h / blockFactor (k+1) l h ^ 2

def blockRatioOI (k l : ℕ) (h : ℝ) : ℝ :=
  blockFactor (k+1) (l+1) h * blockFactor k l h /
    (blockFactor (k+1) l h * blockFactor k (l+1) h)

def blockRatioII (k l : ℕ) (h : ℝ) : ℝ :=
  blockFactor k (l+2) h * blockFactor k l h / blockFactor k (l+1) h ^ 2

theorem blockFactor_positive (k l : ℕ) (h : ℝ) (hk : k ≤ 2) (h0 : 0 ≤ h) :
    0 < blockFactor k l h := by
  have hkcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hkcases with rfl | rfl | rfl <;>
    norm_num [blockFactor, Nat.descFactorial] <;> positivity

theorem block_ratio_OO_A (h : ℝ) : blockRatioOO 0 0 h = 1 + conditionalOO 0 h := by
  norm_num [blockRatioOO, blockFactor, Nat.descFactorial, conditionalOO]

theorem block_ratio_OO_B (h : ℝ) (h0 : 0 ≤ h) :
    blockRatioOO 0 1 h = 1 + conditionalOO 1 h := by
  have h2 : 2+h ≠ 0 := by linarith
  have ha : 1+h/2 ≠ 0 := by positivity
  norm_num [blockRatioOO, blockFactor, Nat.descFactorial, conditionalOO]
  field_simp
  ring

theorem block_ratio_OI_A (h : ℝ) (h0 : 0 ≤ h) :
    blockRatioOI 0 0 h = 1 + conditionalOI 0 h := by
  have h3 : 3+h ≠ 0 := by linarith
  have ha : 1+h/3 ≠ 0 := by positivity
  norm_num [blockRatioOI, blockFactor, Nat.descFactorial, conditionalOI]
  field_simp
  ring

theorem block_ratio_OI_B (h : ℝ) (h0 : 0 ≤ h) :
    blockRatioOI 0 1 h = 1 + conditionalOI 1 h := by
  have ha : 1+h/2 ≠ 0 := by positivity
  have hb : 1+2*h/3 ≠ 0 := by positivity
  norm_num [blockRatioOI, blockFactor, Nat.descFactorial, conditionalOI]
  field_simp
  ring

theorem block_ratio_OI_C (h : ℝ) (h0 : 0 ≤ h) :
    blockRatioOI 1 0 h = 1 + conditionalOI 2 h := by
  have h2 : 2+h ≠ 0 := by linarith
  have ha : 1+h/2 ≠ 0 := by positivity
  norm_num [blockRatioOI, blockFactor, Nat.descFactorial, conditionalOI]
  field_simp
  ring

theorem block_ratio_II_A (h : ℝ) (h0 : 0 ≤ h) :
    blockRatioII 0 0 h = 1 - conditionalII 0 h := by
  have h3 : 3+h ≠ 0 := by linarith
  have ha : 1+h/3 ≠ 0 := by positivity
  norm_num [blockRatioII, blockFactor, Nat.descFactorial, conditionalII]
  field_simp
  ring

theorem block_ratio_II_B (h : ℝ) (h0 : 0 ≤ h) :
    blockRatioII 0 1 h = 1 - conditionalII 1 h := by
  have h3 : 3+2*h ≠ 0 := by positivity
  have ha : 1+2*h/3 ≠ 0 := by positivity
  norm_num [blockRatioII, blockFactor, Nat.descFactorial, conditionalII]
  field_simp
  ring

theorem block_ratio_II_C (h : ℝ) (h0 : 0 ≤ h) :
    blockRatioII 1 0 h = 1 - conditionalII 2 h := by
  have h2 : 2+h ≠ 0 := by linarith
  have ha : 1+h/2 ≠ 0 := by positivity
  norm_num [blockRatioII, blockFactor, Nat.descFactorial, conditionalII]
  field_simp
  ring

theorem block_ratio_OO_of_type (i : PinType) (h : ℝ) (h0 : 0 ≤ h)
    (hk : pinnedOutgoing i + 2 ≤ 2)
    (hkl : pinnedOutgoing i + pinnedIncoming i + 2 ≤ 3) :
    blockRatioOO (pinnedOutgoing i) (pinnedIncoming i) h = 1 + conditionalOO i h := by
  fin_cases i <;> norm_num [pinnedOutgoing, pinnedIncoming] at *
  · exact block_ratio_OO_A h
  · exact block_ratio_OO_B h h0

theorem block_ratio_OI_of_type (i : PinType) (h : ℝ) (h0 : 0 ≤ h)
    (hk : pinnedOutgoing i + 1 ≤ 2)
    (hkl : pinnedOutgoing i + pinnedIncoming i + 2 ≤ 3) :
    blockRatioOI (pinnedOutgoing i) (pinnedIncoming i) h = 1 + conditionalOI i h := by
  fin_cases i <;> norm_num [pinnedOutgoing, pinnedIncoming] at *
  · exact block_ratio_OI_A h h0
  · exact block_ratio_OI_B h h0
  · exact block_ratio_OI_C h h0

theorem block_ratio_II_of_type (i : PinType) (h : ℝ) (h0 : 0 ≤ h)
    (hkl : pinnedOutgoing i + pinnedIncoming i + 2 ≤ 3) :
    blockRatioII (pinnedOutgoing i) (pinnedIncoming i) h = 1 - conditionalII i h := by
  fin_cases i <;> norm_num [pinnedOutgoing, pinnedIncoming] at *
  · exact block_ratio_II_A h h0
  · exact block_ratio_II_B h h0
  · exact block_ratio_II_C h h0

end PoissonReserve.R018
