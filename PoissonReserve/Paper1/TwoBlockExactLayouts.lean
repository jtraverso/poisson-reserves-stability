module

public import PoissonReserve.Paper1.TwoBlockExactAverage

@[expose] public section

/-!
# Closed forms of `exactAv` on the support shapes of a two-block network

Each shape fixes the blocks and requesters of the edges; the value is a sum over the two gates
of products of the edge factors `fPv` (private), `fSo` (shared, other side omitted) and `fSp`
(shared, other side present).
-/

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- Sum over the two gates. -/
def gsum (Φ : Bool → Bool → ℝ) : ℝ :=
  ∑ β₀ : Bool, ∑ β₁ : Bool, bernoulliGateWeight β₀ * bernoulliGateWeight β₁ * Φ β₀ β₁

/-- Shape A: Two private edges in different blocks. -/
theorem exactAv_shapeA (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x w : E) (hxw : x ≠ w)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, w})
    (hsx : net.source x = b₀) (hsw : net.source w = b₁) (hrx : net.requester x = none) (hrw : net.requester w = none)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, w} F = (1/2 : ℝ) ^ 2 * (1/36 : ℝ) *
      gsum (fun β₀ β₁ => fPv (F x) β₀ * fPv (F w) β₁ * 4) := by
  have hcard : ({x, w} : Finset E).card = 2 := by simp [hxw]
  rw [exactAv_factor net _ hS F, gateExpectation_twoBlock b₀ b₁ hne hB, hcard]
  simp only [tsPriv, tsBlock, genG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hxw, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsw, hrx, hrw, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, block_00, block_10, block_01]
  simp only [gsum, Fintype.sum_bool, fPv, fSo, fSp, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Shape H: A private and a shared edge of one block. -/
theorem exactAv_shapeH (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x y : E) (hxy : x ≠ y)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, y})
    (hsx : net.source x = b₀) (hsy : net.source y = b₀) (hrx : net.requester x = none) (hry : net.requester y = some b₁)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, y} F = (1/2 : ℝ) ^ 2 * (1/36 : ℝ) *
      gsum (fun β₀ β₁ => fPv (F x) β₀ * (2 * fSo (F y) β₀ + 4 * fSp (F y) β₀ β₁)) := by
  have hcard : ({x, y} : Finset E).card = 2 := by simp [hxy]
  rw [exactAv_factor net _ hS F, gateExpectation_twoBlock b₀ b₁ hne hB, hcard]
  simp only [tsPriv, tsBlock, genG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hxy, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hrx, hry, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, block_00, block_10, block_01]
  have hh1 := compat_col_ne net.toPhysicalIncidence _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
  have hh2 := compat_slot_ne net.toPhysicalIncidence _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
  simp only [block_20 _ _ _ _ hh1 hh2]
  simp only [gsum, Fintype.sum_bool, fPv, fSo, fSp, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Shape B: Two edges of block `b₀` (private, shared) and a private edge of `b₁`. -/
theorem exactAv_shapeB (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x y w : E) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, y, w})
    (hsx : net.source x = b₀) (hsy : net.source y = b₀) (hsw : net.source w = b₁) (hrx : net.requester x = none) (hry : net.requester y = some b₁) (hrw : net.requester w = none)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, y, w} F = (1/2 : ℝ) ^ 3 * (1/36 : ℝ) *
      gsum (fun β₀ β₁ => fPv (F x) β₀ * fPv (F w) β₁ * (fSo (F y) β₀ + fSp (F y) β₀ β₁)) := by
  have hn0 : x ∉ ({y, w} : Finset E) := by simp [hxy, hxw]
  have hcard : ({x, y, w} : Finset E).card = 3 := by simp [hxy, hxw, hyw]
  rw [exactAv_factor net _ hS F, gateExpectation_twoBlock b₀ b₁ hne hB, hcard]
  simp only [tsPriv, tsBlock, genG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyw, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsw, hrx, hry, hrw, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, block_00, block_10, block_01]
  have hh1 := compat_col_ne net.toPhysicalIncidence _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
  have hh2 := compat_slot_ne net.toPhysicalIncidence _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
  have hh3 := compat_slot_ne net.toPhysicalIncidence _ hS y w (by simp) (by simp) hyw b₁ (Or.inr hry) (Or.inl hsw)
  simp only [block_20 _ _ _ _ hh1 hh2, block_11 _ _ _ hh3]
  simp only [gsum, Fintype.sum_bool, fPv, fSo, fSp, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Shape C: The four-edge layout: a private and a shared edge in each block. -/
theorem exactAv_shapeC (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x y w k : E) (hxy : x ≠ y) (hxw : x ≠ w) (hxk : x ≠ k) (hyw : y ≠ w) (hyk : y ≠ k) (hwk : w ≠ k)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, y, w, k})
    (hsx : net.source x = b₀) (hsy : net.source y = b₀) (hsw : net.source w = b₁) (hsk : net.source k = b₁) (hrx : net.requester x = none) (hry : net.requester y = some b₁) (hrw : net.requester w = none) (hrk : net.requester k = some b₀)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, y, w, k} F = (1/2 : ℝ) ^ 4 * (1/36 : ℝ) *
      gsum (fun β₀ β₁ => fPv (F x) β₀ * fPv (F w) β₁ * fSo (F k) β₁ * fSo (F y) β₀) := by
  have hn0 : x ∉ ({y, w, k} : Finset E) := by simp [hxy, hxw, hxk]
  have hn1 : y ∉ ({w, k} : Finset E) := by simp [hyw, hyk]
  have hcard : ({x, y, w, k} : Finset E).card = 4 := by simp [hxy, hxw, hxk, hyw, hyk, hwk]
  rw [exactAv_factor net _ hS F, gateExpectation_twoBlock b₀ b₁ hne hB, hcard]
  simp only [tsPriv, tsBlock, genG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_pair hwk, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsw, hsk, hrx, hry, hrw, hrk, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, block_00, block_10, block_01]
  have hh1 := compat_col_ne net.toPhysicalIncidence _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
  have hh2 := compat_slot_ne net.toPhysicalIncidence _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
  have hh3 := compat_slot_ne net.toPhysicalIncidence _ hS k x (by simp) (by simp) (Ne.symm hxk) b₀ (Or.inr hrk) (Or.inl hsx)
  have hh4 := compat_slot_ne net.toPhysicalIncidence _ hS k y (by simp) (by simp) (Ne.symm hyk) b₀ (Or.inr hrk) (Or.inl hsy)
  have hh5 := compat_col_ne net.toPhysicalIncidence _ hS w k (by simp) (by simp) hwk (hsw.trans hsk.symm)
  have hh6 := compat_slot_ne net.toPhysicalIncidence _ hS w k (by simp) (by simp) hwk b₁ (Or.inl hsw) (Or.inl hsk)
  have hh7 := compat_slot_ne net.toPhysicalIncidence _ hS y w (by simp) (by simp) hyw b₁ (Or.inr hry) (Or.inl hsw)
  have hh8 := compat_slot_ne net.toPhysicalIncidence _ hS y k (by simp) (by simp) hyk b₁ (Or.inr hry) (Or.inl hsk)
  simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_21 _ _ _ _ _ hh5 hh6 hh7 hh8]
  simp only [gsum, Fintype.sum_bool, fPv, fSo, fSp, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Shape D: A private edge of `b₀` and a shared edge of `b₁`. -/
theorem exactAv_shapeD (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x k : E) (hxk : x ≠ k)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, k})
    (hsx : net.source x = b₀) (hsk : net.source k = b₁) (hrx : net.requester x = none) (hrk : net.requester k = some b₀)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, k} F = (1/2 : ℝ) ^ 2 * (1/36 : ℝ) *
      gsum (fun β₀ β₁ => fPv (F x) β₀ * (fSo (F k) β₁ + fSp (F k) β₁ β₀) * 2) := by
  have hcard : ({x, k} : Finset E).card = 2 := by simp [hxk]
  rw [exactAv_factor net _ hS F, gateExpectation_twoBlock b₀ b₁ hne hB, hcard]
  simp only [tsPriv, tsBlock, genG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hxk, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsk, hrx, hrk, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, block_00, block_10, block_01]
  have hh1 := compat_slot_ne net.toPhysicalIncidence _ hS k x (by simp) (by simp) (Ne.symm hxk) b₀ (Or.inr hrk) (Or.inl hsx)
  simp only [block_11 _ _ _ hh1]
  simp only [gsum, Fintype.sum_bool, fPv, fSo, fSp, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Shape E: A private and a shared edge of `b₀` and a shared edge of `b₁`. -/
theorem exactAv_shapeE (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x y k : E) (hxy : x ≠ y) (hxk : x ≠ k) (hyk : y ≠ k)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, y, k})
    (hsx : net.source x = b₀) (hsy : net.source y = b₀) (hsk : net.source k = b₁) (hrx : net.requester x = none) (hry : net.requester y = some b₁) (hrk : net.requester k = some b₀)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, y, k} F = (1/2 : ℝ) ^ 3 * (1/36 : ℝ) *
      gsum (fun β₀ β₁ => fPv (F x) β₀ * fSo (F k) β₁ * (fSo (F y) β₀ + fSp (F y) β₀ β₁)) := by
  have hn0 : x ∉ ({y, k} : Finset E) := by simp [hxy, hxk]
  have hcard : ({x, y, k} : Finset E).card = 3 := by simp [hxy, hxk, hyk]
  rw [exactAv_factor net _ hS F, gateExpectation_twoBlock b₀ b₁ hne hB, hcard]
  simp only [tsPriv, tsBlock, genG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyk, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsk, hrx, hry, hrk, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, block_00, block_10, block_01]
  have hh1 := compat_col_ne net.toPhysicalIncidence _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
  have hh2 := compat_slot_ne net.toPhysicalIncidence _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
  have hh3 := compat_slot_ne net.toPhysicalIncidence _ hS k x (by simp) (by simp) (Ne.symm hxk) b₀ (Or.inr hrk) (Or.inl hsx)
  have hh4 := compat_slot_ne net.toPhysicalIncidence _ hS k y (by simp) (by simp) (Ne.symm hyk) b₀ (Or.inr hrk) (Or.inl hsy)
  have hh5 := compat_slot_ne net.toPhysicalIncidence _ hS y k (by simp) (by simp) hyk b₁ (Or.inr hry) (Or.inl hsk)
  simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_11 _ _ _ hh5]
  simp only [gsum, Fintype.sum_bool, fPv, fSo, fSp, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Shape F: A private edge of `b₀` and both shared edges of `b₁`. -/
theorem exactAv_shapeF (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x k l : E) (hxk : x ≠ k) (hxl : x ≠ l) (hkl : k ≠ l)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {x, k, l})
    (hsx : net.source x = b₀) (hsk : net.source k = b₁) (hsl : net.source l = b₁) (hrx : net.requester x = none) (hrk : net.requester k = some b₀) (hrl : net.requester l = some b₀)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, k, l} F = (1/2 : ℝ) ^ 3 * (1/36 : ℝ) *
      gsum (fun β₀ β₁ => fPv (F x) β₀ * (fSo (F k) β₁ * fSp (F l) β₁ β₀ + fSp (F k) β₁ β₀ * fSo (F l) β₁)) := by
  have hn0 : x ∉ ({k, l} : Finset E) := by simp [hxk, hxl]
  have hcard : ({x, k, l} : Finset E).card = 3 := by simp [hxk, hxl, hkl]
  rw [exactAv_factor net _ hS F, gateExpectation_twoBlock b₀ b₁ hne hB, hcard]
  simp only [tsPriv, tsBlock, genG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hkl, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsk, hsl, hrx, hrk, hrl, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, block_00, block_10, block_01]
  have hh1 := compat_slot_ne net.toPhysicalIncidence _ hS k x (by simp) (by simp) (Ne.symm hxk) b₀ (Or.inr hrk) (Or.inl hsx)
  have hh2 := compat_slot_ne net.toPhysicalIncidence _ hS l x (by simp) (by simp) (Ne.symm hxl) b₀ (Or.inr hrl) (Or.inl hsx)
  have hh3 := compat_slot_ne net.toPhysicalIncidence _ hS k l (by simp) (by simp) hkl b₀ (Or.inr hrk) (Or.inr hrl)
  have hh4 := compat_col_ne net.toPhysicalIncidence _ hS k l (by simp) (by simp) hkl (hsk.trans hsl.symm)
  have hh5 := compat_slot_ne net.toPhysicalIncidence _ hS k l (by simp) (by simp) hkl b₁ (Or.inl hsk) (Or.inl hsl)
  simp only [block_12 _ _ _ _ hh1 hh2 hh3, block_20 _ _ _ _ hh4 hh5]
  simp only [gsum, Fintype.sum_bool, fPv, fSo, fSp, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Shape G: A shared edge in each block. -/
theorem exactAv_shapeG (net : CompletePhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (y k : E) (hyk : y ≠ k)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {y, k})
    (hsy : net.source y = b₀) (hsk : net.source k = b₁) (hry : net.requester y = some b₁) (hrk : net.requester k = some b₀)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {y, k} F = (1/2 : ℝ) ^ 2 * (1/36 : ℝ) *
      gsum (fun β₀ β₁ => (fSo (F k) β₁ + fSp (F k) β₁ β₀) * (fSo (F y) β₀ + fSp (F y) β₀ β₁)) := by
  have hcard : ({y, k} : Finset E).card = 2 := by simp [hyk]
  rw [exactAv_factor net _ hS F, gateExpectation_twoBlock b₀ b₁ hne hB, hcard]
  simp only [tsPriv, tsBlock, genG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hyk, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsy, hsk, hry, hrk, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, block_00, block_10, block_01]
  have hh1 := compat_slot_ne net.toPhysicalIncidence _ hS k y (by simp) (by simp) (Ne.symm hyk) b₀ (Or.inr hrk) (Or.inl hsy)
  have hh2 := compat_slot_ne net.toPhysicalIncidence _ hS y k (by simp) (by simp) hyk b₁ (Or.inr hry) (Or.inl hsk)
  simp only [block_11 _ _ _ hh1, block_11 _ _ _ hh2]
  simp only [gsum, Fintype.sum_bool, fPv, fSo, fSp, Bool.false_eq_true, ite_true, ite_false]
  ring

end PoissonReserve.Paper1
