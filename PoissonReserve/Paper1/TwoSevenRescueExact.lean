module

public import PoissonReserve.Paper1.TwoSevenLocal

/-!
# Exact rescue gate averages on the supports of a two-block network

Generated from the block factorization: each support layout (pair in different blocks, pair in
one block, triple, quadruple with two private edges) gets its explicit polynomial.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- Exact value of the rescue gate average for the `PairDiff` layout. -/
def rescuePairDiff (pe pf : Bool) (q a c r : ℝ) : ℝ :=
  match pe, pf with
  | true, true => a^2/64 + a*q*r/24 + a*q/24 + q^2*r^2/36 + q^2*r/18 + q^2/36
  | true, false => a^2/64 + a*q*r/48 + 5*a*q/96 + c*q*r/288 + c*q/288 + q^2*r/24 + q^2/24
  | false, true => a^2/64 + a*q*r/48 + 5*a*q/96 + c*q*r/288 + c*q/288 + q^2*r/24 + q^2/24
  | false, false => a^2/64 + a*q/16 + c^2/2304 + c*q/96 + q^2/16

theorem rescuePairDiff_eq (net : PhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (e f : E) (hef : e ≠ f)
    (hS : compatibleSet (physicalCompatible net) {e, f}) (hse : net.source e = b₀) (hsf : net.source f = b₁)  (q a c r : ℝ) :
    rescueGateAverage (restrictIncidence net {e, f} hS) q a c r = rescuePairDiff (net.requester e).isNone (net.requester f).isNone q a c r := by
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := by rw [hB, Finset.pair_comm]
  have hcard : ({e, f} : Finset E).card = 2 := by simp [hef]
  rw [rescueGateAverage_factor, gateExpectation_twoBlock b₀ b₁ hne hB, Fintype.card_coe, hcard]
  rcases two_block_req_cases net b₀ b₁ hB e hse with hre | hre <;>
  rcases two_block_req_cases net b₁ b₀ hB' f hsf with hrf | hrf
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescuePairDiff]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_slot_ne net _ hS f e (by simp) (by simp) (Ne.symm hef) b₀ (Or.inr hrf) (Or.inl hse)
    simp only [block_11 _ _ _ hh1]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescuePairDiff]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inl hsf)
    simp only [block_11 _ _ _ hh1]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescuePairDiff]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_slot_ne net _ hS f e (by simp) (by simp) (Ne.symm hef) b₀ (Or.inr hrf) (Or.inl hse)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inl hsf)
    simp only [block_11 _ _ _ hh1, block_11 _ _ _ hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescuePairDiff]
    ring

/-- Exact value of the rescue gate average for the `PairSame` layout. -/
def rescuePairSame (pe pf : Bool) (q a c r : ℝ) : ℝ :=
  match pe, pf with
  | true, true => a^2/32 + a*q*r/16 + a*q/16 + q^2*r^2/24 + q^2*r/12 + q^2/24
  | true, false => a^2/32 + a*c/192 + a*q*r/32 + 7*a*q/96 + c*q*r/144 + c*q/144 + q^2*r/18 + q^2/18
  | false, true => a^2/32 + a*c/192 + a*q*r/32 + 7*a*q/96 + c*q*r/144 + c*q/144 + q^2*r/18 + q^2/18
  | false, false => a^2/32 + a*c/96 + a*q/12 + c^2/288 + c*q/48 + 5*q^2/72

theorem rescuePairSame_eq (net : PhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (e f : E) (hef : e ≠ f)
    (hS : compatibleSet (physicalCompatible net) {e, f}) (hse : net.source e = b₀) (hsf : net.source f = b₀)  (q a c r : ℝ) :
    rescueGateAverage (restrictIncidence net {e, f} hS) q a c r = rescuePairSame (net.requester e).isNone (net.requester f).isNone q a c r := by
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := by rw [hB, Finset.pair_comm]
  have hcard : ({e, f} : Finset E).card = 2 := by simp [hef]
  rw [rescueGateAverage_factor, gateExpectation_twoBlock b₀ b₁ hne hB, Fintype.card_coe, hcard]
  rcases two_block_req_cases net b₀ b₁ hB e hse with hre | hre <;>
  rcases two_block_req_cases net b₀ b₁ hB f hsf with hrf | hrf
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS e f (by simp) (by simp) hef (hse.trans hsf.symm)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₀ (Or.inl hse) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescuePairSame]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS e f (by simp) (by simp) hef (hse.trans hsf.symm)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₀ (Or.inl hse) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescuePairSame]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS e f (by simp) (by simp) hef (hse.trans hsf.symm)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₀ (Or.inl hse) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescuePairSame]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS e f (by simp) (by simp) hef (hse.trans hsf.symm)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₀ (Or.inl hse) (Or.inl hsf)
    have hh3 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inr hrf)
    simp only [block_20 _ _ _ _ hh1 hh2, block_02 _ _ hh3]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescuePairSame]
    ring

/-- Exact value of the rescue gate average for the `Triple` layout. -/
def rescueTriple (px py pz : Bool) (q a c r : ℝ) : ℝ :=
  match px, py, pz with
  | true, true, true => a^3/256 + 5*a^2*q*r/384 + 5*a^2*q/384 + a*q^2*r^2/64 + a*q^2*r/32 + a*q^2/64 + q^3*r^3/144 + q^3*r^2/48 + q^3*r/48 + q^3/144
  | true, true, false => a^3/256 + a^2*q*r/128 + 7*a^2*q/384 + a*q^2*r^2/192 + a*q^2*r/32 + 5*a*q^2/192 + q^3*r^2/72 + q^3*r/36 + q^3/72
  | true, false, true => a^3/256 + 7*a^2*q*r/768 + 23*a^2*q/1536 + a*c*q*r/1536 + a*c*q/1536 + a*q^2*r^2/192 + 5*a*q^2*r/192 + a*q^2/48 + c*q^2*r^2/1152 + c*q^2*r/576 + c*q^2/1152 + q^3*r^2/96 + q^3*r/48 + q^3/96
  | true, false, false => a^3/256 + a^2*q*r/256 + 31*a^2*q/1536 + a*c*q/768 + 7*a*q^2*r/384 + 13*a*q^2/384 + c*q^2*r/576 + c*q^2/576 + q^3*r/48 + q^3/48
  | false, true, true => a^3/256 + 7*a^2*q*r/768 + 23*a^2*q/1536 + a*c*q*r/1536 + a*c*q/1536 + a*q^2*r^2/192 + 5*a*q^2*r/192 + a*q^2/48 + c*q^2*r^2/1152 + c*q^2*r/576 + c*q^2/1152 + q^3*r^2/96 + q^3*r/48 + q^3/96
  | false, true, false => a^3/256 + a^2*q*r/256 + 31*a^2*q/1536 + a*c*q/768 + 7*a*q^2*r/384 + 13*a*q^2/384 + c*q^2*r/576 + c*q^2/576 + q^3*r/48 + q^3/48
  | false, false, true => a^3/256 + a^2*q*r/192 + 13*a^2*q/768 + a*c*q*r/768 + a*c*q/768 + a*q^2*r/64 + 5*a*q^2/192 + c*q^2*r/288 + c*q^2/288 + q^3*r/72 + q^3/72
  | false, false, false => a^3/256 + 17*a^2*q/768 + a*c*q/384 + a*q^2/24 + c*q^2/144 + q^3/36

theorem rescueTriple_eq (net : PhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x y z : E) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hS : compatibleSet (physicalCompatible net) {x, y, z}) (hsx : net.source x = b₀) (hsy : net.source y = b₀) (hsz : net.source z = b₁)  (q a c r : ℝ) :
    rescueGateAverage (restrictIncidence net {x, y, z} hS) q a c r = rescueTriple (net.requester x).isNone (net.requester y).isNone (net.requester z).isNone q a c r := by
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := by rw [hB, Finset.pair_comm]
  have hcard : ({x, y, z} : Finset E).card = 3 := by simp [hxy, hxz, hyz]
  have hn0 : x ∉ ({y, z} : Finset E) := by simp [hxy, hxz]
  rw [rescueGateAverage_factor, gateExpectation_twoBlock b₀ b₁ hne hB, Fintype.card_coe, hcard]
  rcases two_block_req_cases net b₀ b₁ hB x hsx with hrx | hrx <;>
  rcases two_block_req_cases net b₀ b₁ hB y hsy with hry | hry <;>
  rcases two_block_req_cases net b₁ b₀ hB' z hsz with hrz | hrz
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    simp only [block_20 _ _ _ _ hh1 hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueTriple]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS z x (by simp) (by simp) (Ne.symm hxz) b₀ (Or.inr hrz) (Or.inl hsx)
    have hh4 := compat_slot_ne net _ hS z y (by simp) (by simp) (Ne.symm hyz) b₀ (Or.inr hrz) (Or.inl hsy)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueTriple]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS y z (by simp) (by simp) hyz b₁ (Or.inr hry) (Or.inl hsz)
    simp only [block_20 _ _ _ _ hh1 hh2, block_11 _ _ _ hh3]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueTriple]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS z x (by simp) (by simp) (Ne.symm hxz) b₀ (Or.inr hrz) (Or.inl hsx)
    have hh4 := compat_slot_ne net _ hS z y (by simp) (by simp) (Ne.symm hyz) b₀ (Or.inr hrz) (Or.inl hsy)
    have hh5 := compat_slot_ne net _ hS y z (by simp) (by simp) hyz b₁ (Or.inr hry) (Or.inl hsz)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_11 _ _ _ hh5]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueTriple]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS x z (by simp) (by simp) hxz b₁ (Or.inr hrx) (Or.inl hsz)
    simp only [block_20 _ _ _ _ hh1 hh2, block_11 _ _ _ hh3]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueTriple]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS z x (by simp) (by simp) (Ne.symm hxz) b₀ (Or.inr hrz) (Or.inl hsx)
    have hh4 := compat_slot_ne net _ hS z y (by simp) (by simp) (Ne.symm hyz) b₀ (Or.inr hrz) (Or.inl hsy)
    have hh5 := compat_slot_ne net _ hS x z (by simp) (by simp) hxz b₁ (Or.inr hrx) (Or.inl hsz)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_11 _ _ _ hh5]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueTriple]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS x z (by simp) (by simp) hxz b₁ (Or.inr hrx) (Or.inl hsz)
    have hh4 := compat_slot_ne net _ hS y z (by simp) (by simp) hyz b₁ (Or.inr hry) (Or.inl hsz)
    have hh5 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₁ (Or.inr hrx) (Or.inr hry)
    simp only [block_20 _ _ _ _ hh1 hh2, block_12 _ _ _ _ hh3 hh4 hh5]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueTriple]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS z x (by simp) (by simp) (Ne.symm hxz) b₀ (Or.inr hrz) (Or.inl hsx)
    have hh4 := compat_slot_ne net _ hS z y (by simp) (by simp) (Ne.symm hyz) b₀ (Or.inr hrz) (Or.inl hsy)
    have hh5 := compat_slot_ne net _ hS x z (by simp) (by simp) hxz b₁ (Or.inr hrx) (Or.inl hsz)
    have hh6 := compat_slot_ne net _ hS y z (by simp) (by simp) hyz b₁ (Or.inr hry) (Or.inl hsz)
    have hh7 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₁ (Or.inr hrx) (Or.inr hry)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_12 _ _ _ _ hh5 hh6 hh7]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueTriple]
    ring

/-- Exact value of the rescue gate average for the `Quad` layout. -/
def rescueQuad (pe pf : Bool) (q a c r : ℝ) : ℝ :=
  match pe, pf with
  | true, true => a^4/1024 + a^3*q*r/256 + a^3*q/256 + 5*a^2*q^2*r^2/768 + 5*a^2*q^2*r/384 + 5*a^2*q^2/768 + a*q^3*r^3/192 + a*q^3*r^2/64 + a*q^3*r/64 + a*q^3/192 + q^4*r^4/576 + q^4*r^3/144 + q^4*r^2/96 + q^4*r/144 + q^4/576
  | true, false => a^4/1024 + 3*a^3*q*r/1024 + 5*a^3*q/1024 + 5*a^2*q^2*r^2/1536 + 5*a^2*q^2*r/384 + 5*a^2*q^2/512 + a*q^3*r^3/768 + 3*a*q^3*r^2/256 + 5*a*q^3*r/256 + 7*a*q^3/768 + q^4*r^3/288 + q^4*r^2/96 + q^4*r/96 + q^4/288
  | false, true => a^4/1024 + 3*a^3*q*r/1024 + 5*a^3*q/1024 + 5*a^2*q^2*r^2/1536 + 5*a^2*q^2*r/384 + 5*a^2*q^2/512 + a*q^3*r^3/768 + 3*a*q^3*r^2/256 + 5*a*q^3*r/256 + 7*a*q^3/768 + q^4*r^3/288 + q^4*r^2/96 + q^4*r/96 + q^4/288
  | false, false => a^4/1024 + a^3*q*r/512 + 3*a^3*q/512 + a^2*q^2*r^2/1024 + 17*a^2*q^2*r/1536 + 43*a^2*q^2/3072 + a*q^3*r^2/192 + a*q^3*r/48 + a*q^3/64 + q^4*r^2/144 + q^4*r/72 + q^4/144

theorem rescueQuad_eq (net : PhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f) (hev : e ≠ v) (hef : e ≠ f) (hvf : v ≠ f)
    (hS : compatibleSet (physicalCompatible net) {u, e, v, f}) (hsu : net.source u = b₀) (hse : net.source e = b₀) (hsv : net.source v = b₁) (hsf : net.source f = b₁) (hru : net.requester u = none) (hrv : net.requester v = none) (q a c r : ℝ) :
    rescueGateAverage (restrictIncidence net {u, e, v, f} hS) q a c r = rescueQuad (net.requester e).isNone (net.requester f).isNone q a c r := by
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := by rw [hB, Finset.pair_comm]
  have hcard : ({u, e, v, f} : Finset E).card = 4 := by simp [hue, huv, huf, hev, hef, hvf]
  have hn0 : u ∉ ({e, v, f} : Finset E) := by simp [hue, huv, huf]
  have hn1 : e ∉ ({v, f} : Finset E) := by simp [hev, hef]
  rw [rescueGateAverage_factor, gateExpectation_twoBlock b₀ b₁ hne hB, Fintype.card_coe, hcard]
  rcases two_block_req_cases net b₀ b₁ hB e hse with hre | hre <;>
  rcases two_block_req_cases net b₁ b₀ hB' f hsf with hrf | hrf
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_pair hvf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsu, hse, hsv, hsf, hru, hre, hrv, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS u e (by simp) (by simp) hue (hsu.trans hse.symm)
    have hh2 := compat_slot_ne net _ hS u e (by simp) (by simp) hue b₀ (Or.inl hsu) (Or.inl hse)
    have hh3 := compat_col_ne net _ hS v f (by simp) (by simp) hvf (hsv.trans hsf.symm)
    have hh4 := compat_slot_ne net _ hS v f (by simp) (by simp) hvf b₁ (Or.inl hsv) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2, block_20 _ _ _ _ hh3 hh4]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueQuad]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_pair hvf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsu, hse, hsv, hsf, hru, hre, hrv, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS u e (by simp) (by simp) hue (hsu.trans hse.symm)
    have hh2 := compat_slot_ne net _ hS u e (by simp) (by simp) hue b₀ (Or.inl hsu) (Or.inl hse)
    have hh3 := compat_slot_ne net _ hS f u (by simp) (by simp) (Ne.symm huf) b₀ (Or.inr hrf) (Or.inl hsu)
    have hh4 := compat_slot_ne net _ hS f e (by simp) (by simp) (Ne.symm hef) b₀ (Or.inr hrf) (Or.inl hse)
    have hh5 := compat_col_ne net _ hS v f (by simp) (by simp) hvf (hsv.trans hsf.symm)
    have hh6 := compat_slot_ne net _ hS v f (by simp) (by simp) hvf b₁ (Or.inl hsv) (Or.inl hsf)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_20 _ _ _ _ hh5 hh6]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueQuad]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_pair hvf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsu, hse, hsv, hsf, hru, hre, hrv, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS u e (by simp) (by simp) hue (hsu.trans hse.symm)
    have hh2 := compat_slot_ne net _ hS u e (by simp) (by simp) hue b₀ (Or.inl hsu) (Or.inl hse)
    have hh3 := compat_col_ne net _ hS v f (by simp) (by simp) hvf (hsv.trans hsf.symm)
    have hh4 := compat_slot_ne net _ hS v f (by simp) (by simp) hvf b₁ (Or.inl hsv) (Or.inl hsf)
    have hh5 := compat_slot_ne net _ hS e v (by simp) (by simp) hev b₁ (Or.inr hre) (Or.inl hsv)
    have hh6 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2, block_21 _ _ _ _ _ hh3 hh4 hh5 hh6]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueQuad]
    ring
  · simp only [tsPriv, tsBlock, rescueG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_pair hvf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsu, hse, hsv, hsf, hru, hre, hrv, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS u e (by simp) (by simp) hue (hsu.trans hse.symm)
    have hh2 := compat_slot_ne net _ hS u e (by simp) (by simp) hue b₀ (Or.inl hsu) (Or.inl hse)
    have hh3 := compat_slot_ne net _ hS f u (by simp) (by simp) (Ne.symm huf) b₀ (Or.inr hrf) (Or.inl hsu)
    have hh4 := compat_slot_ne net _ hS f e (by simp) (by simp) (Ne.symm hef) b₀ (Or.inr hrf) (Or.inl hse)
    have hh5 := compat_col_ne net _ hS v f (by simp) (by simp) hvf (hsv.trans hsf.symm)
    have hh6 := compat_slot_ne net _ hS v f (by simp) (by simp) hvf b₁ (Or.inl hsv) (Or.inl hsf)
    have hh7 := compat_slot_ne net _ hS e v (by simp) (by simp) hev b₁ (Or.inr hre) (Or.inl hsv)
    have hh8 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inl hsf)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_21 _ _ _ _ _ hh5 hh6 hh7 hh8]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, rescueQuad]
    ring

end PoissonReserve.Paper1
