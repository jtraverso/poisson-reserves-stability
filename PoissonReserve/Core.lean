module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

/-!
# Finite compression and scalar physical-rank reserve

This module formalizes the finite support-reduction mechanism and the scalar
defect used in R008. `AffineConflict` is an explicit interface, instantiated
for compatible-set polynomials in `Polynomial`. No probability law,
matching transport, posterior sampler, or manuscript-wide Lean closure is
claimed by this module.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transfer the mass at `j` to `i`. -/
def merge (x : ι → ℝ) (i j : ι) (k : ι) : ℝ :=
  x k + (if k = i then x j else 0) - (if k = j then x j else 0)

def intensity (x : ι → ℝ) : ℝ := ∑ i, x i

def support (x : ι → ℝ) : Finset ι := Finset.univ.filter (fun i => 0 < x i)

def compatibleSupport (R : ι → ι → Prop) (x : ι → ℝ) : Prop :=
  ∀ i j, 0 < x i → 0 < x j → i ≠ j → R i j

/-- The three affine evaluations needed at an incompatible pair. -/
def AffineConflict (F : (ι → ℝ) → ℝ) (R : ι → ι → Prop) : Prop :=
  ∀ x i j, i ≠ j → ¬ R i j →
    ∃ A B C : ℝ,
      F x = C + A * x i + B * x j ∧
      F (merge x i j) = C + A * (x i + x j) ∧
      F (merge x j i) = C + B * (x i + x j)

omit [Fintype ι] in
theorem merge_at_left (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    merge x i j i = x i + x j := by
  simp [merge, hij]

omit [Fintype ι] in
theorem merge_at_right (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    merge x i j j = 0 := by
  simp [merge, Ne.symm hij]

omit [Fintype ι] in
theorem merge_away (x : ι → ℝ) {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) :
    merge x i j k = x k := by
  simp [merge, hki, hkj]

theorem merge_intensity (x : ι → ℝ) (i j : ι) :
    intensity (merge x i j) = intensity x := by
  simp [intensity, merge, Finset.sum_sub_distrib, Finset.sum_add_distrib]

omit [Fintype ι] in
theorem merge_nonneg (x : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hx : ∀ k, 0 ≤ x k) : ∀ k, 0 ≤ merge x i j k := by
  intro k
  by_cases hki : k = i
  · subst k
    rw [merge_at_left x hij]
    exact add_nonneg (hx i) (hx j)
  · by_cases hkj : k = j
    · subst k
      rw [merge_at_right x hij]
    · rw [merge_away x hki hkj]
      exact hx k

theorem support_merge (x : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hi : 0 < x i) (hj : 0 < x j) :
    support (merge x i j) = (support x).erase j := by
  ext k
  by_cases hki : k = i
  · subst k
    simp [support, merge, hij, hi, add_pos hi hj]
  · by_cases hkj : k = j
    · subst k
      simp [support, merge, hki]
    · simp [support, merge, hki, hkj]

theorem pair_merge_bound (A B C x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    C + A * x + B * y ≤ C + A * (x + y) ∨
      C + A * x + B * y ≤ C + B * (x + y) := by
  by_cases hab : A ≤ B
  · right
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) hx]
  · left
    have hba : B ≤ A := le_of_lt (lt_of_not_ge hab)
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) hy]

omit [Fintype ι] in
theorem merge_step_of_affine {F : (ι → ℝ) → ℝ} {R : ι → ι → Prop}
    (hF : AffineConflict F R) (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k)
    {i j : ι} (hij : i ≠ j) (hR : ¬ R i j) :
    F x ≤ F (merge x i j) ∨ F x ≤ F (merge x j i) := by
  obtain ⟨A, B, C, h0, h1, h2⟩ := hF x i j hij hR
  rcases pair_merge_bound A B C (x i) (x j) (hx i) (hx j) with h | h
  · left
    simpa only [h0, h1] using h
  · right
    simpa only [h0, h2] using h

/-- Global finite compression, by strict decrease of positive support. -/
theorem exists_compatible_compression {F : (ι → ℝ) → ℝ} {R : ι → ι → Prop}
    (hF : AffineConflict F R) (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∃ y : ι → ℝ, (∀ k, 0 ≤ y k) ∧ intensity y = intensity x ∧
      F x ≤ F y ∧ compatibleSupport R y := by
  classical
  suffices aux : ∀ n (z : ι → ℝ), (support z).card = n → (∀ k, 0 ≤ z k) →
      ∃ y : ι → ℝ, (∀ k, 0 ≤ y k) ∧ intensity y = intensity z ∧
        F z ≤ F y ∧ compatibleSupport R y by
    exact aux _ x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz hn
    by_cases hR : compatibleSupport R z
    · exact ⟨z, hn, rfl, le_rfl, hR⟩
    · simp only [compatibleSupport] at hR
      push Not at hR
      obtain ⟨i, j, hi, hj, hij, hRij⟩ := hR
      rcases merge_step_of_affine hF z hn hij hRij with hstep | hstep
      · have hcard : (support (merge z i j)).card < n := by
          rw [support_merge z hij hi hj, ← hz]
          exact Finset.card_erase_lt_of_mem (by simp [support, hj])
        obtain ⟨y, hy, hmass, hval, hcomp⟩ :=
          ih _ hcard (merge z i j) rfl (merge_nonneg z hij hn)
        exact ⟨y, hy, hmass.trans (merge_intensity z i j), hstep.trans hval, hcomp⟩
      · have hcard : (support (merge z j i)).card < n := by
          rw [support_merge z (Ne.symm hij) hj hi, ← hz]
          exact Finset.card_erase_lt_of_mem (by simp [support, hi])
        obtain ⟨y, hy, hmass, hval, hcomp⟩ :=
          ih _ hcard (merge z j i) rfl (merge_nonneg z (Ne.symm hij) hn)
        exact ⟨y, hy, hmass.trans (merge_intensity z j i), hstep.trans hval, hcomp⟩

/-- A bound on compatible supports extends to every nonnegative vector. -/
theorem bound_from_compatible_support {F : (ι → ℝ) → ℝ} {R : ι → ι → Prop}
    (hF : AffineConflict F R) (B : ℝ → ℝ)
    (hB : ∀ y, (∀ k, 0 ≤ y k) → compatibleSupport R y → F y ≤ B (intensity y))
    (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k) : F x ≤ B (intensity x) := by
  obtain ⟨y, hy, hmass, hval, hcomp⟩ := exists_compatible_compression hF x hx
  simpa only [hmass] using hval.trans (hB y hy hcomp)

theorem pair_defect_identity (ν d : ℝ) (hden : ν * (d - 2) ≠ 0) :
    d * (ν - 1) / (ν * (d - 2)) = 1 - (d - 2 * ν) / (ν * (d - 2)) := by
  have hid : d * (ν - 1) = ν * (d - 2) - (d - 2 * ν) := by ring
  rw [hid, sub_div, div_self hden]

theorem rank_factor_nonneg_le_one (ν d ell : ℝ) (hν : 0 < ν)
    (hell : 0 ≤ ell) (hbound : ell ≤ ν) (hd : 2 * ν < d) :
    0 ≤ d * (ν - ell) / (ν * (d - 2 * ell)) ∧
      d * (ν - ell) / (ν * (d - 2 * ell)) ≤ 1 := by
  have hdpos : 0 < d := by linarith
  have hlast : 0 < d - 2 * ell := by linarith
  have hden : 0 < ν * (d - 2 * ell) := mul_pos hν hlast
  constructor
  · exact div_nonneg (mul_nonneg hdpos.le (sub_nonneg.mpr hbound)) hden.le
  · apply (div_le_one hden).2
    nlinarith [mul_nonneg hell (sub_nonneg.mpr hd.le)]

theorem physical_reserve_pos_le_one (ν d : ℝ) (hν : 1 ≤ ν) (hd : 2 * ν < d) :
    0 < (d - 2 * ν) / (ν * (d - 2)) ∧
      (d - 2 * ν) / (ν * (d - 2)) ≤ 1 := by
  have hνpos : 0 < ν := by linarith
  have hdpos : 0 < d := by linarith
  have hlast : 0 < d - 2 := by linarith
  have hden : 0 < ν * (d - 2) := mul_pos hνpos hlast
  constructor
  · exact div_pos (sub_pos.mpr hd) hden
  · apply (div_le_one hden).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hν) hdpos.le]

theorem physical_reserve_antitone_rank (k ν d : ℝ) (hk : 1 ≤ k)
    (hkν : k ≤ ν) (hd : 2 * ν < d) :
    (d - 2 * ν) / (ν * (d - 2)) ≤ (d - 2 * k) / (k * (d - 2)) := by
  have hkpos : 0 < k := by linarith
  have hνpos : 0 < ν := by linarith
  have hdpos : 0 < d := by linarith
  have hlast : 0 < d - 2 := by linarith
  apply (div_le_div_iff₀ (mul_pos hνpos hlast) (mul_pos hkpos hlast)).2
  nlinarith [mul_nonneg (mul_nonneg hdpos.le hlast.le) (sub_nonneg.mpr hkν)]

omit [Fintype ι] [DecidableEq ι] in
theorem minimum_le_weighted_fraction (s : Finset ι) (X γ : ι → ℝ) (a mass : ℝ)
    (hX : ∀ i ∈ s, 0 ≤ X i) (hγ : ∀ i ∈ s, a ≤ γ i)
    (hsum : ∑ i ∈ s, X i = mass) (hmass : 0 < mass) :
    a ≤ (∑ i ∈ s, γ i * X i) / mass := by
  apply (le_div_iff₀ hmass).2
  calc
    a * mass = ∑ i ∈ s, a * X i := by rw [← hsum, Finset.mul_sum]
    _ ≤ ∑ i ∈ s, γ i * X i := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hγ i hi) (hX i hi)

end PoissonReserve
