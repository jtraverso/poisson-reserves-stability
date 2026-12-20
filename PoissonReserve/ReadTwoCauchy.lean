module

public import PoissonReserve.CubicMatrixBridge
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Real.Sqrt


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019.ReadTwo
variable {Ω E : Type*} [Fintype Ω]

def weightedMean (μ f : Ω → ℝ) : ℝ := ∑ a, μ a * f a

def l2Mean (μ f : Ω → ℝ) : ℝ :=
  Real.sqrt (weightedMean μ (fun a => f a ^ 2))

theorem weightedMean_nonneg (μ f : Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ weightedMean μ f :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (hμ a) (hf a))

theorem weightedMean_mono (μ f g : Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hfg : ∀ a, f a ≤ g a) :
    weightedMean μ f ≤ weightedMean μ g :=
  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hfg a) (hμ a))

theorem weightedMean_const (μ : Ω → ℝ) (hμ : ∑ a, μ a = 1) (c : ℝ) :
    weightedMean μ (fun _ => c) = c := by
  unfold weightedMean
  rw [← Finset.sum_mul, hμ, one_mul]

theorem weightedMean_mul_const (μ f : Ω → ℝ) (c : ℝ) :
    weightedMean μ (fun a => c * f a) = c * weightedMean μ f := by
  unfold weightedMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem weighted_cauchy_squared (μ f g : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    weightedMean μ (fun a => f a * g a) ^ 2 ≤
      weightedMean μ (fun a => f a ^ 2) * weightedMean μ (fun a => g a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => Real.sqrt (μ a) * f a) (fun a => Real.sqrt (μ a) * g a)
  have hpair : ∀ a, (Real.sqrt (μ a) * f a) * (Real.sqrt (μ a) * g a) =
      μ a * (f a * g a) := by
    intro a
    calc
      _ = (Real.sqrt (μ a)) ^ 2 * (f a * g a) := by ring
      _ = _ := by rw [Real.sq_sqrt (hμ a)]
  have hsquare : ∀ (v : Ω → ℝ) a, (Real.sqrt (μ a) * v a) ^ 2 = μ a * v a ^ 2 := by
    intro v a
    rw [mul_pow, Real.sq_sqrt (hμ a)]
  simpa only [hpair, hsquare, weightedMean] using h

theorem weighted_cauchy (μ f g : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    weightedMean μ (fun a => f a * g a) ≤ l2Mean μ f * l2Mean μ g := by
  have hf := weightedMean_nonneg μ (fun a => f a ^ 2) hμ (fun a => sq_nonneg _)
  have hg := weightedMean_nonneg μ (fun a => g a ^ 2) hμ (fun a => sq_nonneg _)
  have h := weighted_cauchy_squared μ f g hμ
  have hfs : l2Mean μ f ^ 2 = weightedMean μ (fun a => f a ^ 2) := Real.sq_sqrt hf
  have hgs : l2Mean μ g ^ 2 = weightedMean μ (fun a => g a ^ 2) := Real.sq_sqrt hg
  have hprod : 0 ≤ l2Mean μ f * l2Mean μ g :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (weightedMean μ (fun a => f a * g a) + l2Mean μ f * l2Mean μ g)]

theorem l2Mean_const (μ : Ω → ℝ) (hμ : ∑ a, μ a = 1)
    (c : ℝ) (hc : 0 ≤ c) : l2Mean μ (fun _ => c) = c := by
  unfold l2Mean
  rw [weightedMean_const μ hμ (c ^ 2), Real.sqrt_sq hc]

theorem weightedMean_le_l2Mean (μ f : Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hnorm : ∑ a, μ a = 1) :
    weightedMean μ f ≤ l2Mean μ f := by
  have h := weighted_cauchy μ f (fun _ => 1) hμ
  simpa [l2Mean_const μ hnorm 1 (by norm_num)] using h

variable [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem small_product_cauchy (μ : Ω → ℝ) (f : E → Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hnorm : ∑ a, μ a = 1)
    (S : Finset E) (hS : S.card ≤ 2) :
    weightedMean μ (fun a => ∏ e ∈ S, f e a) ≤ ∏ e ∈ S, l2Mean μ (f e) := by
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · have hz : S = ∅ := Finset.card_eq_zero.mp hzero
    simp [hz, weightedMean_const μ hnorm 1]
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hone
    simpa [he] using weightedMean_le_l2Mean μ (f e) hμ hnorm
  · obtain ⟨e, g, heg, he⟩ := Finset.card_eq_two.mp htwo
    simpa [he, heg] using weighted_cauchy μ (f e) (f g) hμ

theorem one_variable_read_two (μ : Ω → ℝ) (f : E → Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hnorm : ∑ a, μ a = 1)
    (hf : ∀ e a, 0 ≤ f e a) (a₀ : Ω)
    (S : Finset E) (hS : S.card ≤ 2)
    (hconst : ∀ e, e ∉ S → ∀ a, f e a = f e a₀) :
    weightedMean μ (fun a => ∏ e, f e a) ≤ ∏ e, l2Mean μ (f e) := by
  let C : ℝ := ∏ e ∈ Finset.univ \ S, f e a₀
  have hC : 0 ≤ C := Finset.prod_nonneg (fun e _ => hf e a₀)
  have houtside : ∀ a, (∏ e ∈ Finset.univ \ S, f e a) = C := by
    intro a
    apply Finset.prod_congr rfl
    intro e he
    exact hconst e (Finset.mem_sdiff.mp he).2 a
  have hfull : ∀ a, (∏ e, f e a) = C * ∏ e ∈ S, f e a := by
    intro a
    rw [← Finset.prod_sdiff (Finset.subset_univ S), houtside a]
  have houtnorm : (∏ e ∈ Finset.univ \ S, l2Mean μ (f e)) = C := by
    apply Finset.prod_congr rfl
    intro e he
    have hfun : f e = fun _ => f e a₀ := funext (hconst e (Finset.mem_sdiff.mp he).2)
    rw [hfun]
    exact l2Mean_const μ hnorm (f e a₀) (hf e a₀)
  have hfullnorm : (∏ e, l2Mean μ (f e)) = C * ∏ e ∈ S, l2Mean μ (f e) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), houtnorm]
  simp_rw [hfull]
  rw [weightedMean_mul_const, hfullnorm]
  exact mul_le_mul_of_nonneg_left (small_product_cauchy μ f hμ hnorm S hS) hC

end PoissonReserve.R019.ReadTwo
