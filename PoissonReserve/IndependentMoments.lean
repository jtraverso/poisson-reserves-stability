module

public import PoissonReserve.ReadTwoArbitrary


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019.ReadTwo

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq I]

theorem independentMean_add (μ : I → Ω → ℝ) (f g : (I → Ω) → ℝ) :
    independentMean μ (fun x => f x + g x) = independentMean μ f + independentMean μ g := by
  unfold independentMean
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]

theorem independentMean_sub (μ : I → Ω → ℝ) (f g : (I → Ω) → ℝ) :
    independentMean μ (fun x => f x - g x) = independentMean μ f - independentMean μ g := by
  unfold independentMean
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

theorem independentMean_const_mul (μ : I → Ω → ℝ) (f : (I → Ω) → ℝ) (c : ℝ) :
    independentMean μ (fun x => c * f x) = c * independentMean μ f := by
  unfold independentMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Exact factorization of tensor products under the explicitly defined product measure. -/
theorem independentMean_product (μ : I → Ω → ℝ) (f : I → Ω → ℝ) :
    independentMean μ (fun x => ∏ i, f i (x i)) = ∏ i, weightedMean (μ i) (f i) := by
  unfold independentMean weightedMean
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => μ i a * f i a)).symm

theorem independentMean_one (μ : I → Ω → ℝ) (hnorm : ∀ i, ∑ a, μ i a = 1) :
    independentMean μ (fun _ => 1) = 1 := by
  have h := independentMean_product μ (fun _ _ => 1)
  simpa [weightedMean, hnorm] using h

theorem independentMean_const (μ : I → Ω → ℝ) (hnorm : ∀ i, ∑ a, μ i a = 1) (c : ℝ) :
    independentMean μ (fun _ => c) = c := by
  have h := independentMean_const_mul μ (fun _ => 1) c
  simpa [independentMean_one μ hnorm] using h

theorem independentMean_single (μ : I → Ω → ℝ) (hnorm : ∀ i, ∑ a, μ i a = 1)
    (i : I) (f : Ω → ℝ) :
    independentMean μ (fun x => f (x i)) = weightedMean (μ i) f := by
  let F : I → Ω → ℝ := fun k a => if k = i then f a else 1
  have hpoint : ∀ x : I → Ω, (∏ k, F k (x k)) = f (x i) := by
    intro x
    simp [F]
  have hm : ∀ k, weightedMean (μ k) (F k) = if k = i then weightedMean (μ i) f else 1 := by
    intro k
    by_cases hki : k = i
    · subst k
      simp [F]
    · simp [F, hki, weightedMean_const (μ k) (hnorm k) 1]
  have h := independentMean_product μ F
  simpa only [hpoint, hm, Fintype.prod_ite_eq'] using h

theorem independentMean_pair (μ : I → Ω → ℝ) (hnorm : ∀ i, ∑ a, μ i a = 1)
    (i j : I) (hij : i ≠ j) (f g : Ω → ℝ) :
    independentMean μ (fun x => f (x i) * g (x j)) =
      weightedMean (μ i) f * weightedMean (μ j) g := by
  let F : I → Ω → ℝ := fun k a => (if k = i then f a else 1) * (if k = j then g a else 1)
  have hpoint : ∀ x : I → Ω, (∏ k, F k (x k)) = f (x i) * g (x j) := by
    intro x
    dsimp only [F]
    rw [Finset.prod_mul_distrib]
    simp
  have hm : ∀ k, weightedMean (μ k) (F k) =
      (if k = i then weightedMean (μ i) f else 1) *
      (if k = j then weightedMean (μ j) g else 1) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp [F, hij]
    · by_cases hkj : k = j
      · subst k
        simp [F, hki]
      · simp [F, hki, hkj, weightedMean_const (μ k) (hnorm k) 1]
  have h := independentMean_product μ F
  simpa only [hpoint, hm, Finset.prod_mul_distrib, Fintype.prod_ite_eq'] using h

end PoissonReserve.R019.ReadTwo
