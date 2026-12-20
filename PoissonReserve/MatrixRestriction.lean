module

public import PoissonReserve.ReverseCauchy

/-!
# Restriction and zero padding of finite quadratic forms

The absence of a positive plane is preserved by arbitrary coordinate
pullbacks and by zero padding.  These lemmas identify restricted conditional
Hessians with their fixed-coordinate representations.
-/

@[expose] public section


noncomputable section

open scoped BigOperators

namespace PoissonReserve.R019

open PoissonReserve.R018

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def coordinateLift (f : κ → ι) (x : κ → ℝ) (i : ι) : ℝ := by
  classical
  exact ∑ a, if f a = i then x a else 0

omit [Fintype ι] in
theorem coordinateLift_combination (f : κ → ι) (x y : κ → ℝ) (a b : ℝ) :
    coordinateLift f (fun k => a * x k + b * y k) =
      fun i => a * coordinateLift f x i + b * coordinateLift f y i := by
  classical
  funext i
  simp only [coordinateLift, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

theorem sum_mul_coordinateLift (f : κ → ι) (x : κ → ℝ) (g : ι → ℝ) :
    (∑ i, g i * coordinateLift f x i) = ∑ a, g (f a) * x a := by
  classical
  simp only [coordinateLift, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite]

theorem bilinear_coordinate_pullback (M : ι → ι → ℝ) (f : κ → ι)
    (x y : κ → ℝ) :
    realBilinearForm M (coordinateLift f x) (coordinateLift f y) =
      realBilinearForm (fun a b => M (f a) (f b)) x y := by
  classical
  unfold realBilinearForm
  simp_rw [sum_mul_coordinateLift]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have h : (∑ i, M i (f b) * coordinateLift f x i * y b) =
      (∑ a, M (f a) (f b) * x a) * y b := by
    rw [← Finset.sum_mul, sum_mul_coordinateLift]
  rw [h, Finset.sum_mul]

theorem quadratic_coordinate_pullback (M : ι → ι → ℝ) (f : κ → ι)
    (x : κ → ℝ) :
    realQuadraticForm M (coordinateLift f x) =
      realQuadraticForm (fun a b => M (f a) (f b)) x :=
  bilinear_coordinate_pullback M f x x

theorem noPositivePlane_coordinate_pullback (M : ι → ι → ℝ) (f : κ → ι)
    (hM : HasNoPositivePlane M) :
    HasNoPositivePlane (fun a b => M (f a) (f b)) := by
  intro x y hxy
  apply hM (coordinateLift f x) (coordinateLift f y)
  intro a b hab
  rw [← coordinateLift_combination, quadratic_coordinate_pullback]
  exact hxy a b hab

def zeroPaddedMatrix (f : κ → ι) (M : κ → κ → ℝ) (i j : ι) : ℝ := by
  classical
  exact ∑ a, ∑ b, if f a = i ∧ f b = j then M a b else 0

theorem bilinear_zeroPaddedMatrix (M : κ → κ → ℝ) (f : κ → ι)
    (x y : ι → ℝ) :
    realBilinearForm (zeroPaddedMatrix f M) x y =
      realBilinearForm M (fun a => x (f a)) (fun b => y (f b)) := by
  classical
  unfold realBilinearForm zeroPaddedMatrix
  simp_rw [Finset.sum_mul]
  conv_lhs =>
    arg 2
    intro i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs =>
    arg 2
    intro i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [ite_and, ite_mul]

theorem quadratic_zeroPaddedMatrix (M : κ → κ → ℝ) (f : κ → ι)
    (x : ι → ℝ) :
    realQuadraticForm (zeroPaddedMatrix f M) x =
      realQuadraticForm M (fun a => x (f a)) :=
  bilinear_zeroPaddedMatrix M f x x

theorem noPositivePlane_zeroPaddedMatrix (M : κ → κ → ℝ) (f : κ → ι)
    (hM : HasNoPositivePlane M) : HasNoPositivePlane (zeroPaddedMatrix f M) := by
  intro x y hxy
  apply hM (fun a => x (f a)) (fun a => y (f a))
  intro a b hab
  have h := hxy a b hab
  rwa [quadratic_zeroPaddedMatrix] at h

omit [Fintype ι] in
theorem zeroPaddedMatrix_on_range (M : κ → κ → ℝ) (f : κ → ι)
    (hf : Function.Injective f) (a b : κ) :
    zeroPaddedMatrix f M (f a) (f b) = M a b := by
  classical
  simp [zeroPaddedMatrix, hf.eq_iff, ite_and]

theorem noPositivePlane_zeroPaddedMatrix_iff (M : κ → κ → ℝ) (f : κ → ι)
    (hf : Function.Injective f) :
    HasNoPositivePlane (zeroPaddedMatrix f M) ↔ HasNoPositivePlane M := by
  constructor
  · intro h
    have hp := noPositivePlane_coordinate_pullback (zeroPaddedMatrix f M) f h
    simpa only [zeroPaddedMatrix_on_range M f hf] using hp
  · exact noPositivePlane_zeroPaddedMatrix M f

omit [Fintype ι] in
theorem zeroPaddedMatrix_outside (M : κ → κ → ℝ) (f : κ → ι) (i j : ι)
    (h : (¬ ∃ a, f a = i) ∨ (¬ ∃ b, f b = j)) :
    zeroPaddedMatrix f M i j = 0 := by
  classical
  unfold zeroPaddedMatrix
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  have hn : ¬ (f a = i ∧ f b = j) := by
    intro hij
    rcases h with hi | hj
    · exact hi ⟨a, hij.1⟩
    · exact hj ⟨b, hij.2⟩
  simp [hn]

omit [Fintype ι] in
theorem zeroPaddedMatrix_restriction_eq (M : ι → ι → ℝ) (f : κ → ι)
    (hf : Function.Injective f)
    (hz : ∀ i j, (¬ ∃ a, f a = i) ∨ (¬ ∃ b, f b = j) → M i j = 0) :
    zeroPaddedMatrix f (fun a b => M (f a) (f b)) = M := by
  classical
  funext i j
  by_cases hi : ∃ a, f a = i
  · by_cases hj : ∃ b, f b = j
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      exact zeroPaddedMatrix_on_range _ f hf a b
    · rw [zeroPaddedMatrix_outside _ f i j (Or.inr hj), hz i j (Or.inr hj)]
  · rw [zeroPaddedMatrix_outside _ f i j (Or.inl hi), hz i j (Or.inl hi)]

theorem noPositivePlane_restriction_iff (M : ι → ι → ℝ) (f : κ → ι)
    (hf : Function.Injective f)
    (hz : ∀ i j, (¬ ∃ a, f a = i) ∨ (¬ ∃ b, f b = j) → M i j = 0) :
    HasNoPositivePlane (fun a b => M (f a) (f b)) ↔ HasNoPositivePlane M := by
  constructor
  · intro h
    have hp := noPositivePlane_zeroPaddedMatrix _ f h
    rwa [zeroPaddedMatrix_restriction_eq M f hf hz] at hp
  · exact noPositivePlane_coordinate_pullback M f

end PoissonReserve.R019
