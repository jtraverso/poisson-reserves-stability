module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# P9, two banks: rational LP-dual quantities for the certified table

`lpq s d j ζ` is the dual value `ζ C_j(1/s) + Σ_{a,b} (R_d(a) R_d(b) - ζ)_+ b_{(j-a-b,a,b)}` of the
type relaxation for equal activity shares `1/3`, and `targetq s j g = C_j(g/s)`.
-/

@[expose] public section


open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1.TwoBanks

/-- `C_k(1/s)`. -/
def cq (s k : ℕ) : ℚ := ∏ i ∈ range k, (1 - (i : ℚ) / s)

/-- `R_d(k) = ∏_{i<k} d/(d-i)`. -/
def rq (d k : ℕ) : ℚ := ∏ i ∈ range k, ((d : ℚ) / ((d : ℚ) - i))

/-- Ceiling `b_k` for the state `(j-a-b, a, b)` with shares `1/3`. -/
def bq (s j a b : ℕ) : ℚ :=
  (j.factorial : ℚ) / (((j - a - b).factorial : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ)) /
    3 ^ j * (cq s (j - a - b) * cq s a * cq s b)

/-- The dual certificate value. -/
def lpq (s d j : ℕ) (ζ : ℚ) : ℚ :=
  ζ * cq s j + ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1 - a),
    (if ζ < rq d a * rq d b then (rq d a * rq d b - ζ) * bq s j a b else 0)

/-- `C_j(g/s)`. -/
def targetq (s j : ℕ) (g : ℚ) : ℚ := ∏ i ∈ range j, (1 - (i : ℚ) * g / s)

def checkTable (s d : ℕ) (g : ℚ) (zs : List ℚ) : Bool :=
  (List.range (s - 1)).all fun i =>
    decide (0 ≤ zs.getD i 0) && decide (lpq s d (i + 2) (zs.getD i 0) ≤ targetq s (i + 2) g)

theorem checkTable_sound {s d : ℕ} {g : ℚ} {zs : List ℚ} (h : checkTable s d g zs = true)
    (j : ℕ) (hj : 2 ≤ j) (hjs : j ≤ s) :
    0 ≤ zs.getD (j - 2) 0 ∧ lpq s d j (zs.getD (j - 2) 0) ≤ targetq s j g := by
  unfold checkTable at h
  rw [List.all_eq_true] at h
  have := h (j - 2) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, show j - 2 + 2 = j by omega] at this
  exact this

/-- LP thresholds for `j = 2, …, 16` (`s = 16`, `d = 32`), from the archived receipt. -/
def zs16 : List ℚ := [1, 1, 1, 32/31, 512/465, 262144/216225, 8388608/6270525, 268435456/181845225, 134217728/79008615, 2147483648/1027111995, 2147483648/828316125, 8589934592/2484948375, 274877906944/57153812625, 140737488355328/19489450105125, 72057594037927936/6139176783114375]

theorem table16_check : checkTable 16 32 (34393 / 40000) zs16 = true := by decide +kernel

end PoissonReserve.Paper1.TwoBanks
