/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Unnormalized fractions of natural numbers

The kernel evaluates `Nat` operations on literals directly, but it unfolds the `Int` and `Rat`
operations: every `Rat` sum runs a `gcd`, a case split and a normalization, and builds proof terms.
Here a rational is a triple `(p, n, d)` of naturals standing for `(p - n) / d`. No operation
normalizes or branches on a sign, and every definition is written with the bare `Nat` functions.

`Rep x q` says that the triple `x` represents the rational `q`; each operation comes with the
lemma that it represents the corresponding rational operation, exactly.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-- The positive part of an integer, by the raw recursor. -/
noncomputable def ip (z : ℤ) : ℕ := Int.rec (fun n => n) (fun _ => 0) z

/-- The negative part of an integer, by the raw recursor. -/
noncomputable def im (z : ℤ) : ℕ := Int.rec (fun _ => 0) (fun n => Nat.succ n) z

theorem ip_sub_im (z : ℤ) : ((ip z : ℕ) : ℚ) - ((im z : ℕ) : ℚ) = z := by
  cases z with
  | ofNat n => simp [ip, im]
  | negSucc n => simp [ip, im, Int.cast_negSucc]

/-- Conjunction of Booleans that the kernel reduces with one recursor step. -/
noncomputable def cand (a b : Bool) : Bool := Bool.rec false b a

@[inherit_doc] infixr:35 " &&& " => cand

theorem cand_eq_true {a b : Bool} : (a &&& b) = true ↔ a = true ∧ b = true := by
  cases a <;> simp [cand]

/-- Choice by a Boolean that the kernel reduces with one recursor step. -/
noncomputable def bite {α : Type} (c : Bool) (a b : α) : α := Bool.rec b a c

@[simp] theorem bite_true {α : Type} (a b : α) : bite true a b = a := rfl
@[simp] theorem bite_false {α : Type} (a b : α) : bite false a b = b := rfl

/-- The fraction `(p - n) / d`. -/
structure F where
  (p n d : ℕ)

namespace F

noncomputable def ofQ (q : ℚ) : F := ⟨ip q.num, im q.num, q.den⟩

def add (x y : F) : F :=
  ⟨Nat.add (Nat.mul x.p y.d) (Nat.mul y.p x.d), Nat.add (Nat.mul x.n y.d) (Nat.mul y.n x.d),
    Nat.mul x.d y.d⟩

def neg (x : F) : F := ⟨x.n, x.p, x.d⟩

def sub (x y : F) : F :=
  ⟨Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d), Nat.add (Nat.mul x.n y.d) (Nat.mul y.p x.d),
    Nat.mul x.d y.d⟩

def mul (x y : F) : F :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n), Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p),
    Nat.mul x.d y.d⟩

def divN (x : F) (k : ℕ) : F := ⟨x.p, x.n, Nat.mul x.d k⟩

def mulN (x : F) (k : ℕ) : F := ⟨Nat.mul x.p k, Nat.mul x.n k, x.d⟩

/-- `x / y` for `0 < y`. -/
def divP (x y : F) : F :=
  ⟨Nat.mul x.p y.d, Nat.mul x.n y.d, Nat.mul x.d (Nat.sub y.p y.n)⟩

def le (x y : F) : Bool :=
  Nat.ble (Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d))
    (Nat.add (Nat.mul y.p x.d) (Nat.mul x.n y.d))

def lt (x y : F) : Bool :=
  Nat.ble (Nat.succ (Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d)))
    (Nat.add (Nat.mul y.p x.d) (Nat.mul x.n y.d))

def eq (x y : F) : Bool :=
  Nat.beq (Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d))
    (Nat.add (Nat.mul y.p x.d) (Nat.mul x.n y.d))

def nonneg (x : F) : Bool := Nat.ble x.n x.p

def pos (x : F) : Bool := Nat.ble (Nat.succ x.n) x.p

/-- `x` represents `q`. -/
def Rep (x : F) (q : ℚ) : Prop := 0 < x.d ∧ (x.p : ℚ) - x.n = q * x.d

theorem rep_ofQ (q : ℚ) : Rep (ofQ q) q := by
  refine ⟨q.den_pos, ?_⟩
  simp only [ofQ]
  rw [ip_sub_im, Rat.mul_den_eq_num]

theorem rep_nat (k : ℕ) : Rep ⟨k, 0, 1⟩ k := ⟨Nat.one_pos, by simp⟩

section
variable {x y : F} {a b : ℚ}

theorem Rep.d_pos (h : Rep x a) : (0 : ℚ) < x.d := by exact_mod_cast h.1

theorem Rep.add (hx : Rep x a) (hy : Rep y b) : Rep (F.add x y) (a + b) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  simp only [F.add, Nat.add_eq, Nat.mul_eq]; push_cast
  linear_combination (y.d : ℚ) * hx.2 + (x.d : ℚ) * hy.2

theorem Rep.neg (hx : Rep x a) : Rep (F.neg x) (-a) := by
  refine ⟨hx.1, ?_⟩
  simp only [F.neg]
  linear_combination -hx.2

theorem Rep.sub (hx : Rep x a) (hy : Rep y b) : Rep (F.sub x y) (a - b) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  simp only [F.sub, Nat.add_eq, Nat.mul_eq]; push_cast
  linear_combination (y.d : ℚ) * hx.2 - (x.d : ℚ) * hy.2

theorem Rep.mul (hx : Rep x a) (hy : Rep y b) : Rep (F.mul x y) (a * b) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  simp only [F.mul, Nat.add_eq, Nat.mul_eq]; push_cast
  linear_combination ((y.p : ℚ) - y.n) * hx.2 + a * x.d * hy.2

theorem Rep.divN (hx : Rep x a) {k : ℕ} (hk : 0 < k) : Rep (F.divN x k) (a / k) := by
  refine ⟨Nat.mul_pos hx.1 hk, ?_⟩
  have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [F.divN, Nat.mul_eq]; push_cast
  rw [hx.2]; field_simp

theorem Rep.mulN (hx : Rep x a) (k : ℕ) : Rep (F.mulN x k) (a * k) := by
  refine ⟨hx.1, ?_⟩
  simp only [F.mulN, Nat.mul_eq]; push_cast
  linear_combination (k : ℚ) * hx.2

theorem Rep.pos_iff (hx : Rep x a) : F.pos x = true ↔ 0 < a := by
  have hd := hx.d_pos
  rw [F.pos, Nat.ble_eq, Nat.succ_le_iff, ← Nat.cast_lt (α := ℚ), ← sub_pos, hx.2]
  exact mul_pos_iff_of_pos_right hd

theorem Rep.nonneg_iff (hx : Rep x a) : F.nonneg x = true ↔ 0 ≤ a := by
  have hd := hx.d_pos
  rw [F.nonneg, Nat.ble_eq, ← Nat.cast_le (α := ℚ), ← sub_nonneg, hx.2]
  exact mul_nonneg_iff_of_pos_right hd

theorem Rep.divP (hx : Rep x a) (hy : Rep y b) (hb : 0 < b) : Rep (F.divP x y) (a / b) := by
  have hlt : y.n < y.p := by
    have := hy.pos_iff.2 hb
    rwa [F.pos, Nat.ble_eq, Nat.succ_le_iff] at this
  refine ⟨Nat.mul_pos hx.1 (Nat.sub_pos_of_lt hlt), ?_⟩
  simp only [F.divP, Nat.mul_eq, Nat.sub_eq]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le, hy.2]
  rw [← sub_mul, hx.2]; field_simp

private theorem cross (hx : Rep x a) (hy : Rep y b) :
    ((y.p : ℚ) * x.d + x.n * y.d) - (x.p * y.d + y.n * x.d) = (b - a) * (x.d * y.d) := by
  linear_combination (x.d : ℚ) * hy.2 - (y.d : ℚ) * hx.2

theorem Rep.le_iff (hx : Rep x a) (hy : Rep y b) : F.le x y = true ↔ a ≤ b := by
  have hd : (0 : ℚ) < x.d * y.d := mul_pos hx.d_pos hy.d_pos
  rw [F.le, Nat.ble_eq, ← Nat.cast_le (α := ℚ), ← sub_nonneg]
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [cross hx hy, mul_nonneg_iff_of_pos_right hd, sub_nonneg]

theorem Rep.lt_iff (hx : Rep x a) (hy : Rep y b) : F.lt x y = true ↔ a < b := by
  have hd : (0 : ℚ) < x.d * y.d := mul_pos hx.d_pos hy.d_pos
  rw [F.lt, Nat.ble_eq, Nat.succ_le_iff, ← Nat.cast_lt (α := ℚ), ← sub_pos]
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [cross hx hy, mul_pos_iff_of_pos_right hd, sub_pos]

theorem Rep.eq_iff (hx : Rep x a) (hy : Rep y b) : F.eq x y = true ↔ a = b := by
  have hd : (x.d : ℚ) * y.d ≠ 0 := (mul_pos hx.d_pos hy.d_pos).ne'
  rw [F.eq, Nat.beq_eq, ← Nat.cast_inj (R := ℚ), eq_comm, ← sub_eq_zero]
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [cross hx hy, mul_eq_zero, or_iff_left hd, sub_eq_zero, eq_comm]

end

end F

end PoissonReserve.Paper1
