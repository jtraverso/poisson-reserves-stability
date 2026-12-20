module

public import PoissonReserve.Paper1.TwoSevenLocal

/-!
# Exact repair gate averages on the supports of a two-block network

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

/-- Exact value of the repair gate average for the `PairDiff` layout. -/
def repairPairDiff (pe pf : Bool) (q a h : ℝ) : ℝ :=
  match pe, pf with
  | true, true => a^2/64 + a*h*q/72 + a*q/24 + h^2*q^2/324 + h*q^2/54 + q^2/36
  | true, false => a^2/64 + 5*a*h*q/288 + a*q/24 + h^2*q^2/216 + 5*h*q^2/216 + q^2/36
  | false, true => a^2/64 + 5*a*h*q/288 + a*q/24 + h^2*q^2/216 + 5*h*q^2/216 + q^2/36
  | false, false => a^2/64 + a*h*q/48 + a*q/24 + h^2*q^2/144 + h*q^2/36 + q^2/36

theorem repairPairDiff_eq (net : PhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (e f : E) (hef : e ≠ f)
    (hS : compatibleSet (physicalCompatible net) {e, f}) (hse : net.source e = b₀) (hsf : net.source f = b₁)  (q a h : ℝ) :
    repairGateAverage (restrictIncidence net {e, f} hS) q a h = repairPairDiff (net.requester e).isNone (net.requester f).isNone q a h := by
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := by rw [hB, Finset.pair_comm]
  have hcard : ({e, f} : Finset E).card = 2 := by simp [hef]
  rw [repairGateAverage_factor, gateExpectation_twoBlock b₀ b₁ hne hB, Fintype.card_coe, hcard]
  rcases two_block_req_cases net b₀ b₁ hB e hse with hre | hre <;>
  rcases two_block_req_cases net b₁ b₀ hB' f hsf with hrf | hrf
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairPairDiff]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_slot_ne net _ hS f e (by simp) (by simp) (Ne.symm hef) b₀ (Or.inr hrf) (Or.inl hse)
    simp only [block_11 _ _ _ hh1]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairPairDiff]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inl hsf)
    simp only [block_11 _ _ _ hh1]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairPairDiff]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_slot_ne net _ hS f e (by simp) (by simp) (Ne.symm hef) b₀ (Or.inr hrf) (Or.inl hse)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inl hsf)
    simp only [block_11 _ _ _ hh1, block_11 _ _ _ hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairPairDiff]
    ring

/-- Exact value of the repair gate average for the `PairSame` layout. -/
def repairPairSame (pe pf : Bool) (q a h : ℝ) : ℝ :=
  match pe, pf with
  | true, true => a^2/32 + a*h*q/48 + a*q/16 + h^2*q^2/216 + h*q^2/36 + q^2/24
  | true, false => a^2/32 + a*h*q/48 + a*q/16 + h^2*q^2/216 + h*q^2/36 + q^2/24
  | false, true => a^2/32 + a*h*q/48 + a*q/16 + h^2*q^2/216 + h*q^2/36 + q^2/24
  | false, false => a^2/32 + a*h*q/48 + a*q/16 + h*q^2/36 + q^2/24

theorem repairPairSame_eq (net : PhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (e f : E) (hef : e ≠ f)
    (hS : compatibleSet (physicalCompatible net) {e, f}) (hse : net.source e = b₀) (hsf : net.source f = b₀)  (q a h : ℝ) :
    repairGateAverage (restrictIncidence net {e, f} hS) q a h = repairPairSame (net.requester e).isNone (net.requester f).isNone q a h := by
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := by rw [hB, Finset.pair_comm]
  have hcard : ({e, f} : Finset E).card = 2 := by simp [hef]
  rw [repairGateAverage_factor, gateExpectation_twoBlock b₀ b₁ hne hB, Fintype.card_coe, hcard]
  rcases two_block_req_cases net b₀ b₁ hB e hse with hre | hre <;>
  rcases two_block_req_cases net b₀ b₁ hB f hsf with hrf | hrf
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS e f (by simp) (by simp) hef (hse.trans hsf.symm)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₀ (Or.inl hse) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairPairSame]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS e f (by simp) (by simp) hef (hse.trans hsf.symm)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₀ (Or.inl hse) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairPairSame]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS e f (by simp) (by simp) hef (hse.trans hsf.symm)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₀ (Or.inl hse) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairPairSame]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_pair hef, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hse, hsf, hre, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS e f (by simp) (by simp) hef (hse.trans hsf.symm)
    have hh2 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₀ (Or.inl hse) (Or.inl hsf)
    have hh3 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inr hrf)
    simp only [block_20 _ _ _ _ hh1 hh2, block_02 _ _ hh3]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairPairSame]
    ring

/-- Exact value of the repair gate average for the `Triple` layout. -/
def repairTriple (px py pz : Bool) (q a h : ℝ) : ℝ :=
  match px, py, pz with
  | true, true, true => a^3/256 + 5*a^2*h*q/1152 + 5*a^2*q/384 + a*h^2*q^2/576 + a*h*q^2/96 + a*q^2/64 + h^3*q^3/3888 + h^2*q^3/432 + h*q^3/144 + q^3/144
  | true, true, false => a^3/256 + a^2*h*q/128 + 5*a^2*q/384 + 7*a*h^2*q^2/1728 + 5*a*h*q^2/288 + a*q^2/64 + h^3*q^3/1296 + 7*h^2*q^3/1296 + 5*h*q^3/432 + q^3/144
  | true, false, true => a^3/256 + 23*a^2*h*q/4608 + 5*a^2*q/384 + a*h^2*q^2/432 + 7*a*h*q^2/576 + a*q^2/64 + h^3*q^3/2592 + h^2*q^3/324 + 7*h*q^3/864 + q^3/144
  | true, false, false => a^3/256 + 13*a^2*h*q/1536 + 5*a^2*q/384 + a*h^2*q^2/192 + 11*a*h*q^2/576 + a*q^2/64 + h^3*q^3/864 + h^2*q^3/144 + 11*h*q^3/864 + q^3/144
  | false, true, true => a^3/256 + 23*a^2*h*q/4608 + 5*a^2*q/384 + a*h^2*q^2/432 + 7*a*h*q^2/576 + a*q^2/64 + h^3*q^3/2592 + h^2*q^3/324 + 7*h*q^3/864 + q^3/144
  | false, true, false => a^3/256 + 13*a^2*h*q/1536 + 5*a^2*q/384 + a*h^2*q^2/192 + 11*a*h*q^2/576 + a*q^2/64 + h^3*q^3/864 + h^2*q^3/144 + 11*h*q^3/864 + q^3/144
  | false, false, true => a^3/256 + 13*a^2*h*q/2304 + 5*a^2*q/384 + a*h^2*q^2/576 + a*h*q^2/72 + a*q^2/64 + h^2*q^3/432 + h*q^3/108 + q^3/144
  | false, false, false => a^3/256 + 7*a^2*h*q/768 + 5*a^2*q/384 + a*h^2*q^2/192 + a*h*q^2/48 + a*q^2/64 + h^2*q^3/144 + h*q^3/72 + q^3/144

theorem repairTriple_eq (net : PhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (x y z : E) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hS : compatibleSet (physicalCompatible net) {x, y, z}) (hsx : net.source x = b₀) (hsy : net.source y = b₀) (hsz : net.source z = b₁)  (q a h : ℝ) :
    repairGateAverage (restrictIncidence net {x, y, z} hS) q a h = repairTriple (net.requester x).isNone (net.requester y).isNone (net.requester z).isNone q a h := by
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := by rw [hB, Finset.pair_comm]
  have hcard : ({x, y, z} : Finset E).card = 3 := by simp [hxy, hxz, hyz]
  have hn0 : x ∉ ({y, z} : Finset E) := by simp [hxy, hxz]
  rw [repairGateAverage_factor, gateExpectation_twoBlock b₀ b₁ hne hB, Fintype.card_coe, hcard]
  rcases two_block_req_cases net b₀ b₁ hB x hsx with hrx | hrx <;>
  rcases two_block_req_cases net b₀ b₁ hB y hsy with hry | hry <;>
  rcases two_block_req_cases net b₁ b₀ hB' z hsz with hrz | hrz
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    simp only [block_20 _ _ _ _ hh1 hh2]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairTriple]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS z x (by simp) (by simp) (Ne.symm hxz) b₀ (Or.inr hrz) (Or.inl hsx)
    have hh4 := compat_slot_ne net _ hS z y (by simp) (by simp) (Ne.symm hyz) b₀ (Or.inr hrz) (Or.inl hsy)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairTriple]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS y z (by simp) (by simp) hyz b₁ (Or.inr hry) (Or.inl hsz)
    simp only [block_20 _ _ _ _ hh1 hh2, block_11 _ _ _ hh3]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairTriple]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS z x (by simp) (by simp) (Ne.symm hxz) b₀ (Or.inr hrz) (Or.inl hsx)
    have hh4 := compat_slot_ne net _ hS z y (by simp) (by simp) (Ne.symm hyz) b₀ (Or.inr hrz) (Or.inl hsy)
    have hh5 := compat_slot_ne net _ hS y z (by simp) (by simp) hyz b₁ (Or.inr hry) (Or.inl hsz)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_11 _ _ _ hh5]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairTriple]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS x z (by simp) (by simp) hxz b₁ (Or.inr hrx) (Or.inl hsz)
    simp only [block_20 _ _ _ _ hh1 hh2, block_11 _ _ _ hh3]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairTriple]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS z x (by simp) (by simp) (Ne.symm hxz) b₀ (Or.inr hrz) (Or.inl hsx)
    have hh4 := compat_slot_ne net _ hS z y (by simp) (by simp) (Ne.symm hyz) b₀ (Or.inr hrz) (Or.inl hsy)
    have hh5 := compat_slot_ne net _ hS x z (by simp) (by simp) hxz b₁ (Or.inr hrx) (Or.inl hsz)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_11 _ _ _ hh5]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairTriple]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS x z (by simp) (by simp) hxz b₁ (Or.inr hrx) (Or.inl hsz)
    have hh4 := compat_slot_ne net _ hS y z (by simp) (by simp) hyz b₁ (Or.inr hry) (Or.inl hsz)
    have hh5 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₁ (Or.inr hrx) (Or.inr hry)
    simp only [block_20 _ _ _ _ hh1 hh2, block_12 _ _ _ _ hh3 hh4 hh5]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairTriple]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_pair hyz, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsx, hsy, hsz, hrx, hry, hrz, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS x y (by simp) (by simp) hxy (hsx.trans hsy.symm)
    have hh2 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₀ (Or.inl hsx) (Or.inl hsy)
    have hh3 := compat_slot_ne net _ hS z x (by simp) (by simp) (Ne.symm hxz) b₀ (Or.inr hrz) (Or.inl hsx)
    have hh4 := compat_slot_ne net _ hS z y (by simp) (by simp) (Ne.symm hyz) b₀ (Or.inr hrz) (Or.inl hsy)
    have hh5 := compat_slot_ne net _ hS x z (by simp) (by simp) hxz b₁ (Or.inr hrx) (Or.inl hsz)
    have hh6 := compat_slot_ne net _ hS y z (by simp) (by simp) hyz b₁ (Or.inr hry) (Or.inl hsz)
    have hh7 := compat_slot_ne net _ hS x y (by simp) (by simp) hxy b₁ (Or.inr hrx) (Or.inr hry)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_12 _ _ _ _ hh5 hh6 hh7]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairTriple]
    ring

/-- Exact value of the repair gate average for the `Quad` layout. -/
def repairQuad (pe pf : Bool) (q a h : ℝ) : ℝ :=
  match pe, pf with
  | true, true => a^4/1024 + a^3*h*q/768 + a^3*q/256 + 5*a^2*h^2*q^2/6912 + 5*a^2*h*q^2/1152 + 5*a^2*q^2/768 + a*h^3*q^3/5184 + a*h^2*q^3/576 + a*h*q^3/192 + a*q^3/192 + h^4*q^4/46656 + h^3*q^4/3888 + h^2*q^4/864 + h*q^4/432 + q^4/576
  | true, false => a^4/1024 + a^3*h*q/512 + a^3*q/256 + 5*a^2*h^2*q^2/3456 + 5*a^2*h*q^2/768 + 5*a^2*q^2/768 + 5*a*h^3*q^3/10368 + a*h^2*q^3/288 + a*h*q^3/128 + a*q^3/192 + h^4*q^4/15552 + 5*h^3*q^4/7776 + h^2*q^4/432 + h*q^4/288 + q^4/576
  | false, true => a^4/1024 + a^3*h*q/512 + a^3*q/256 + 5*a^2*h^2*q^2/3456 + 5*a^2*h*q^2/768 + 5*a^2*q^2/768 + 5*a*h^3*q^3/10368 + a*h^2*q^3/288 + a*h*q^3/128 + a*q^3/192 + h^4*q^4/15552 + 5*h^3*q^4/7776 + h^2*q^4/432 + h*q^4/288 + q^4/576
  | false, false => a^4/1024 + a^3*h*q/384 + a^3*q/256 + a^2*h^2*q^2/384 + 5*a^2*h*q^2/576 + 5*a^2*q^2/768 + a*h^3*q^3/864 + 11*a*h^2*q^3/1728 + a*h*q^3/96 + a*q^3/192 + h^4*q^4/5184 + h^3*q^4/648 + 11*h^2*q^4/2592 + h*q^4/216 + q^4/576

theorem repairQuad_eq (net : PhysicalIncidence E B R) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f) (hev : e ≠ v) (hef : e ≠ f) (hvf : v ≠ f)
    (hS : compatibleSet (physicalCompatible net) {u, e, v, f}) (hsu : net.source u = b₀) (hse : net.source e = b₀) (hsv : net.source v = b₁) (hsf : net.source f = b₁) (hru : net.requester u = none) (hrv : net.requester v = none) (q a h : ℝ) :
    repairGateAverage (restrictIncidence net {u, e, v, f} hS) q a h = repairQuad (net.requester e).isNone (net.requester f).isNone q a h := by
  have hB' : (Finset.univ : Finset B) = {b₁, b₀} := by rw [hB, Finset.pair_comm]
  have hcard : ({u, e, v, f} : Finset E).card = 4 := by simp [hue, huv, huf, hev, hef, hvf]
  have hn0 : u ∉ ({e, v, f} : Finset E) := by simp [hue, huv, huf]
  have hn1 : e ∉ ({v, f} : Finset E) := by simp [hev, hef]
  rw [repairGateAverage_factor, gateExpectation_twoBlock b₀ b₁ hne hB, Fintype.card_coe, hcard]
  rcases two_block_req_cases net b₀ b₁ hB e hse with hre | hre <;>
  rcases two_block_req_cases net b₁ b₀ hB' f hsf with hrf | hrf
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_pair hvf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsu, hse, hsv, hsf, hru, hre, hrv, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS u e (by simp) (by simp) hue (hsu.trans hse.symm)
    have hh2 := compat_slot_ne net _ hS u e (by simp) (by simp) hue b₀ (Or.inl hsu) (Or.inl hse)
    have hh3 := compat_col_ne net _ hS v f (by simp) (by simp) hvf (hsv.trans hsf.symm)
    have hh4 := compat_slot_ne net _ hS v f (by simp) (by simp) hvf b₁ (Or.inl hsv) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2, block_20 _ _ _ _ hh3 hh4]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairQuad]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_pair hvf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsu, hse, hsv, hsf, hru, hre, hrv, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS u e (by simp) (by simp) hue (hsu.trans hse.symm)
    have hh2 := compat_slot_ne net _ hS u e (by simp) (by simp) hue b₀ (Or.inl hsu) (Or.inl hse)
    have hh3 := compat_slot_ne net _ hS f u (by simp) (by simp) (Ne.symm huf) b₀ (Or.inr hrf) (Or.inl hsu)
    have hh4 := compat_slot_ne net _ hS f e (by simp) (by simp) (Ne.symm hef) b₀ (Or.inr hrf) (Or.inl hse)
    have hh5 := compat_col_ne net _ hS v f (by simp) (by simp) hvf (hsv.trans hsf.symm)
    have hh6 := compat_slot_ne net _ hS v f (by simp) (by simp) hvf b₁ (Or.inl hsv) (Or.inl hsf)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_20 _ _ _ _ hh5 hh6]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairQuad]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_pair hvf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsu, hse, hsv, hsf, hru, hre, hrv, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS u e (by simp) (by simp) hue (hsu.trans hse.symm)
    have hh2 := compat_slot_ne net _ hS u e (by simp) (by simp) hue b₀ (Or.inl hsu) (Or.inl hse)
    have hh3 := compat_col_ne net _ hS v f (by simp) (by simp) hvf (hsv.trans hsf.symm)
    have hh4 := compat_slot_ne net _ hS v f (by simp) (by simp) hvf b₁ (Or.inl hsv) (Or.inl hsf)
    have hh5 := compat_slot_ne net _ hS e v (by simp) (by simp) hev b₁ (Or.inr hre) (Or.inl hsv)
    have hh6 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inl hsf)
    simp only [block_20 _ _ _ _ hh1 hh2, block_21 _ _ _ _ _ hh3 hh4 hh5 hh6]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairQuad]
    ring
  · simp only [tsPriv, tsBlock, repairG, hB, Finset.prod_pair hne, prod_subtype_dite, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_pair hvf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true, restrict_source, restrict_requester, restrict_column, restrict_slot, hsu, hse, hsv, hsf, hru, hre, hrv, hrf, twoGate_left, twoGate_right b₀ b₁ hne, Ne.symm hne, hne, reduceCtorEq, if_true, if_false, Option.some.injEq, one_mul, mul_one, Option.isNone_none, Option.isNone_some, block_00, block_10, block_01]
    have hh1 := compat_col_ne net _ hS u e (by simp) (by simp) hue (hsu.trans hse.symm)
    have hh2 := compat_slot_ne net _ hS u e (by simp) (by simp) hue b₀ (Or.inl hsu) (Or.inl hse)
    have hh3 := compat_slot_ne net _ hS f u (by simp) (by simp) (Ne.symm huf) b₀ (Or.inr hrf) (Or.inl hsu)
    have hh4 := compat_slot_ne net _ hS f e (by simp) (by simp) (Ne.symm hef) b₀ (Or.inr hrf) (Or.inl hse)
    have hh5 := compat_col_ne net _ hS v f (by simp) (by simp) hvf (hsv.trans hsf.symm)
    have hh6 := compat_slot_ne net _ hS v f (by simp) (by simp) hvf b₁ (Or.inl hsv) (Or.inl hsf)
    have hh7 := compat_slot_ne net _ hS e v (by simp) (by simp) hev b₁ (Or.inr hre) (Or.inl hsv)
    have hh8 := compat_slot_ne net _ hS e f (by simp) (by simp) hef b₁ (Or.inr hre) (Or.inl hsf)
    simp only [block_21 _ _ _ _ _ hh1 hh2 hh3 hh4, block_21 _ _ _ _ _ hh5 hh6 hh7 hh8]
    simp only [Fintype.sum_bool, gateBit, bernoulliGateWeight, if_true, Bool.false_eq_true, if_false, repairQuad]
    ring

end PoissonReserve.Paper1
