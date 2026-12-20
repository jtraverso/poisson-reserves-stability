module

public import PoissonReserve.RescueRequirementAverages


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def requirementBankPolynomial {E : Type*} (c : ℕ → ℝ) (q t r : ℝ)
    (req : E → RescueRequirement) (S : Finset E) : ℝ :=
  c ((S.filter (fun e => req e = .trigger)).card) * ∏ e ∈ S, requirementMajorant (req e) q t r

theorem requirementMajorant_survival_factor (req : RescueRequirement) (q t r : ℝ) :
    requirementMajorant req q t r =
      (if ∃ p, req = .ordinary p then q else 1) * requirementMajorant req 1 t r := by
  cases req with
  | impossible => simp [requirementMajorant]
  | retained => simp [requirementMajorant]
  | ordinary p => cases p <;> simp [requirementMajorant]
  | trigger => simp [requirementMajorant]

theorem requirementMajorant_product_factor {E : Type*}
    (req : E → RescueRequirement) (S : Finset E) (q t r : ℝ) :
    (∏ e ∈ S, requirementMajorant (req e) q t r) =
      q ^ ((S.filter (fun e => ∃ p, req e = .ordinary p)).card) *
        ∏ e ∈ S, requirementMajorant (req e) 1 t r := by
  classical
  simp_rw [requirementMajorant_survival_factor (req _) q t r]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter]
  simp

theorem requirementBankPolynomial_nonneg {E : Type*}
    (c : ℕ → ℝ) (q t r : ℝ) (req : E → RescueRequirement) (S : Finset E)
    (hc : ∀ k, 0 ≤ c k) (hq : 0 ≤ q) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    0 ≤ requirementBankPolynomial c q t r req S :=
  mul_nonneg (hc _) (Finset.prod_nonneg (fun e _ => requirementMajorant_nonneg (req e) q t r hq ht hr))

theorem requirementBankPolynomial_impossible {E : Type*}
    (c : ℕ → ℝ) (q t r : ℝ) (req : E → RescueRequirement) (S : Finset E)
    (e : E) (he : e ∈ S) (hi : req e = .impossible) :
    requirementBankPolynomial c q t r req S = 0 := by
  unfold requirementBankPolynomial
  rw [Finset.prod_eq_zero he (by simp [hi,requirementMajorant])]
  simp

end PoissonReserve.R019
