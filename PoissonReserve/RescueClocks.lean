module

public import PoissonReserve.RescueRowProcess
public import PoissonReserve.RedirectionLaw
public import PoissonReserve.FinitePosterior
public import Mathlib.Algebra.BigOperators.Fin

/-! Exact finite coupling and posterior advancement of affine row clocks. -/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def binaryClockWeight (a : ℝ) (b : Bool) : ℝ := if b then a else 1 - a

def coupledClockWeight (a b : ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then a else if k = 1 then b - a else 1 - b

def clockEarly (k : Fin 3) : Bool := decide (k = 0)
def clockLate (k : Fin 3) : Bool := decide (k ≠ 2)

theorem coupledClockWeight_probability (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    probabilityWeights (coupledClockWeight a b) := by
  constructor
  · intro k
    fin_cases k <;> simp [coupledClockWeight] <;> linarith
  · simp [coupledClockWeight, Fin.sum_univ_succ]

theorem binaryClockWeight_probability (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    probabilityWeights (binaryClockWeight a) := by
  constructor
  · intro b
    cases b <;> simp [binaryClockWeight] <;> linarith
  · simp [binaryClockWeight]

theorem clockEarly_mass (a b : ℝ) (x : Bool) :
    (∑ k, if clockEarly k = x then coupledClockWeight a b k else 0) = binaryClockWeight a x := by
  cases x <;> simp [clockEarly, coupledClockWeight, binaryClockWeight, Fin.sum_univ_succ]

theorem clockLate_mass (a b : ℝ) (x : Bool) :
    (∑ k, if clockLate k = x then coupledClockWeight a b k else 0) = binaryClockWeight b x := by
  cases x <;> simp [clockLate, coupledClockWeight, binaryClockWeight, Fin.sum_univ_succ]

theorem clockEarly_le_clockLate (k : Fin 3) : clockEarly k = true → clockLate k = true := by
  fin_cases k <;> decide

def affineClockRate (offset slope t : ℝ) : ℝ := offset + slope * t

theorem affineClockRate_monotone (offset slope u v : ℝ) (hs : 0 ≤ slope) (huv : u ≤ v) :
    affineClockRate offset slope u ≤ affineClockRate offset slope v := by
  unfold affineClockRate
  linarith [mul_le_mul_of_nonneg_left huv hs]

def clockContinuation (a b : ℝ) (present : Bool) (next : Bool) : ℝ :=
  if present then (if next then 1 else 0)
  else binaryClockWeight ((b - a) / (1 - a)) next

theorem clockContinuation_probability (a b : ℝ) (_ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (present : Bool) : probabilityWeights (clockContinuation a b present) := by
  cases present
  · apply binaryClockWeight_probability
    · exact div_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (hab.trans hb))
    · by_cases ha1 : a = 1
      · simp [ha1]
      · have hden : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne (hab.trans hb) ha1)
        apply (div_le_one hden).2
        linarith
  · constructor
    · intro next
      cases next <;> norm_num [clockContinuation]
    · norm_num [clockContinuation, Fintype.sum_bool]

theorem clockContinuation_transport (a b : ℝ) (_ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (next : Bool) :
    (∑ present, binaryClockWeight a present * clockContinuation a b present next) =
      binaryClockWeight b next := by
  by_cases ha1 : a = 1
  · have hb1 : b = 1 := by linarith
    cases next <;> simp [clockContinuation, binaryClockWeight, ha1, hb1]
  · have hden : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    cases next <;> simp [clockContinuation, binaryClockWeight]
      <;> field_simp <;> ring

end PoissonReserve.R019
