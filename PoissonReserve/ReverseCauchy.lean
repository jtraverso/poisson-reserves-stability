module

public import PoissonReserve.ConditionalCurvature

/-!
# Reverse Cauchy from absence of a positive plane

This module proves a finite-dimensional quadratic-form implication needed by
the direct cubic coefficient bridge. It does not formalize the cubic
propagation lemma, coefficient contractions, or the concrete matching law.
-/

@[expose] public section


noncomputable section

open scoped BigOperators

namespace PoissonReserve.R018

variable {ι : Type*} [Fintype ι]

def realBilinearForm (M : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * x i * y j

def realQuadraticForm (M : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  realBilinearForm M x x

def HasNoPositivePlane (M : ι → ι → ℝ) : Prop :=
  ∀ x y : ι → ℝ,
    ¬ (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < realQuadraticForm M (fun i => a * x i + b * y i))

theorem realBilinearForm_symmetric (M : ι → ι → ℝ)
    (hM : ∀ i j, M i j = M j i) (x y : ι → ℝ) :
    realBilinearForm M x y = realBilinearForm M y x := by
  unfold realBilinearForm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hM j i]
  ring

theorem realBilinearForm_linear_right (M : ι → ι → ℝ)
    (x y z : ι → ℝ) (a b : ℝ) :
    realBilinearForm M x (fun i => a * y i + b * z i) =
      a * realBilinearForm M x y + b * realBilinearForm M x z := by
  have hp : ∀ i j,
      M i j * x i * (a * y j + b * z j) =
        a * (M i j * x i * y j) + b * (M i j * x i * z j) := by
    intro i j
    ring
  unfold realBilinearForm
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem realQuadraticForm_combination (M : ι → ι → ℝ)
    (hM : ∀ i j, M i j = M j i) (x y : ι → ℝ) (a b : ℝ) :
    realQuadraticForm M (fun i => a * x i + b * y i) =
      a ^ 2 * realQuadraticForm M x +
        2 * a * b * realBilinearForm M x y + b ^ 2 * realQuadraticForm M y := by
  have hp : ∀ i j,
      M i j * (a * x i + b * y i) * (a * x j + b * y j) =
        a ^ 2 * (M i j * x i * x j) +
          (a * b) * (M i j * x i * y j) +
          (a * b) * (M i j * y i * x j) +
          b ^ 2 * (M i j * y i * y j) := by
    intro i j
    ring
  have hexpand : realQuadraticForm M (fun i => a * x i + b * y i) =
      a ^ 2 * realQuadraticForm M x +
        (a * b) * realBilinearForm M x y +
        (a * b) * realBilinearForm M y x +
        b ^ 2 * realQuadraticForm M y := by
    unfold realQuadraticForm realBilinearForm
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand, realBilinearForm_symmetric M hM y x]
  ring

theorem noPositivePlane_orthogonal_nonpos (M : ι → ι → ℝ)
    (hM : ∀ i j, M i j = M j i) (hplane : HasNoPositivePlane M)
    (x y : ι → ℝ) (hx : 0 < realQuadraticForm M x)
    (horth : realBilinearForm M x y = 0) :
    realQuadraticForm M y ≤ 0 := by
  by_contra hnot
  have hy : 0 < realQuadraticForm M y := lt_of_not_ge hnot
  apply hplane x y
  intro a b hab
  rw [realQuadraticForm_combination M hM x y a b, horth]
  simp only [mul_zero, add_zero]
  rcases hab with ha | hb
  · have hp := mul_pos (sq_pos_of_ne_zero ha) hx
    have hn := mul_nonneg (sq_nonneg b) (le_of_lt hy)
    linarith
  · have hp := mul_pos (sq_pos_of_ne_zero hb) hy
    have hn := mul_nonneg (sq_nonneg a) (le_of_lt hx)
    linarith

theorem reverse_cauchy_of_noPositivePlane (M : ι → ι → ℝ)
    (hM : ∀ i j, M i j = M j i) (hplane : HasNoPositivePlane M)
    (x y : ι → ℝ) (hx : 0 < realQuadraticForm M x) :
    realQuadraticForm M x * realQuadraticForm M y ≤
      (realBilinearForm M x y) ^ 2 := by
  let t : ℝ := realBilinearForm M x y / realQuadraticForm M x
  let z : ι → ℝ := fun i => (-t) * x i + y i
  have hx0 : realQuadraticForm M x ≠ 0 := ne_of_gt hx
  have hz : z = fun i => (-t) * x i + 1 * y i := by
    funext i
    simp [z]
  have horth : realBilinearForm M x z = 0 := by
    rw [hz, realBilinearForm_linear_right]
    change -t * realQuadraticForm M x + 1 * realBilinearForm M x y = 0
    dsimp [t]
    field_simp
    ring
  have hnonpos := noPositivePlane_orthogonal_nonpos M hM hplane x z hx horth
  have hid : realQuadraticForm M x * realQuadraticForm M z =
      realQuadraticForm M x * realQuadraticForm M y -
        (realBilinearForm M x y) ^ 2 := by
    rw [hz, realQuadraticForm_combination M hM x y (-t) 1]
    dsimp [t]
    field_simp
    ring
  have hmul := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx) hnonpos
  rw [hid] at hmul
  linarith

theorem reverse_cauchy_div_of_noPositivePlane (M : ι → ι → ℝ)
    (hM : ∀ i j, M i j = M j i) (hplane : HasNoPositivePlane M)
    (x y : ι → ℝ) (hx : 0 < realQuadraticForm M x) :
    realQuadraticForm M y ≤
      (realBilinearForm M x y) ^ 2 / realQuadraticForm M x := by
  apply (le_div_iff₀ hx).2
  simpa only [mul_comm] using reverse_cauchy_of_noPositivePlane M hM hplane x y hx

end PoissonReserve.R018
