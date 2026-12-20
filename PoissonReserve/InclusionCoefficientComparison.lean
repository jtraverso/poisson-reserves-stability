module

public import PoissonReserve.ArrayCurvatureProfile


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E Ω₀ Ω₁ : Type*} [Fintype E] [DecidableEq E] [Fintype Ω₀] [Fintype Ω₁]

omit [Fintype Ω₀] [Fintype Ω₁] [DecidableEq E] in
theorem arrayCoefficient_of_inclusion_domination (q₀ q₁ : Finset E→ℝ) (b : E→ℝ)
    (j : ℕ) (C : ℝ) (hb : ∀e,0≤b e)
    (h : ∀A,A.card=j→q₀ A≤C*q₁ A) :
    arrayCoefficient q₀ b j≤C*arrayCoefficient q₁ b j := by
  simp only [arrayCoefficient_eq_powersetCard]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  have hh := mul_le_mul_of_nonneg_right (h A (Finset.mem_powersetCard.mp hA).2)
    (show 0≤∏e∈A,b e from Finset.prod_nonneg (fun e _ => hb e))
  simpa only [mul_assoc] using hh

/-- Compatible-set inclusion domination suffices for coefficient domination;
incompatible sets vanish for both actual laws. -/
theorem generatingCoefficient_compare_on_compatible (R : E→E→Prop)
    (μ₀ : Ω₀→ℝ) (M₀ : Ω₀→Finset E) (μ₁ : Ω₁→ℝ) (M₁ : Ω₁→Finset E)
    (h₀ : lawCompatible R μ₀ M₀) (h₁ : lawCompatible R μ₁ M₁)
    (b : E→ℝ) (hb : ∀e,0≤b e) (j : ℕ) (C : ℝ)
    (h : ∀A,compatibleSet R A→A.card=j→inclusionMass μ₀ M₀ A≤C*inclusionMass μ₁ M₁ A) :
    (generatingPolynomial μ₀ M₀ b).coeff j≤C*(generatingPolynomial μ₁ M₁ b).coeff j := by
  rw [←arrayCoefficient_generatingPolynomial,←arrayCoefficient_generatingPolynomial]
  apply arrayCoefficient_of_inclusion_domination _ _ b j C hb
  intro A hA
  by_cases hcomp : compatibleSet R A
  · exact h A hcomp hA
  · rw [inclusionMass_zero_of_incompatible μ₀ M₀ h₀ A hcomp,
      inclusionMass_zero_of_incompatible μ₁ M₁ h₁ A hcomp,mul_zero]

end PoissonReserve.R019
