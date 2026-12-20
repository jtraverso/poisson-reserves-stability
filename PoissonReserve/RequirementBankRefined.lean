module

public import PoissonReserve.RequirementMeanBounds
public import PoissonReserve.BankAvoidanceAlgebra


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem rescueBankInflation_half (d q t : ℝ) (j : ℕ)
    (hd : 0 < d) (hq : 0 < q) (ht : 0 ≤ t) :
    rescueBankInflation d (q/2) (t/2) j = rescueBankInflation d q t j := by
  rw [rescueBankInflation_binomial d (q/2) (t/2) j hd (by positivity) (by positivity),
    rescueBankInflation_binomial d q t j hd hq ht]
  have hden : d*q+t ≠ 0 := ne_of_gt (by positivity)
  have hhalf : d*(q/2)+t/2 ≠ 0 := ne_of_gt (by positivity)
  have hp : (t/2)/(d*(q/2)+t/2)=t/(d*q+t) := by field_simp
  rw [hp]

theorem requirement_parts_div (req : RescueRequirement) (q t r d : ℝ) :
    requirementOrdinaryPart req q r + requirementTriggerPart req t/d =
      requirementMajorant req q (t/d) r := by
  cases req <;> simp [requirementOrdinaryPart,requirementTriggerPart,requirementMajorant]

theorem requirement_mean_parts (req : Bool → RescueRequirement) (q t r d : ℝ) :
    (∑ a : Bool, (1/2 : ℝ)*requirementOrdinaryPart (req a) q r) +
      (∑ a : Bool, (1/2 : ℝ)*requirementTriggerPart (req a) t)/d =
    ∑ a : Bool, (1/2 : ℝ)*requirementMajorant (req a) q (t/d) r := by
  calc
    _ = ∑ a : Bool, (1/2 : ℝ)*(requirementOrdinaryPart (req a) q r +
        requirementTriggerPart (req a) t/d) := by
      simp only [Fintype.sum_bool]
      ring
    _ = _ := Finset.sum_congr rfl (fun a _ =>
      congrArg (fun z : ℝ => (1/2)*z) (requirement_parts_div (req a) q t r d))

variable {E R : Type*} [DecidableEq E] [Fintype R] [DecidableEq R]

theorem requirementBankPolynomial_refined_bound (d q t r : ℝ)
    (row : E → R) (S : Finset E) (hinj : Set.InjOn row (↑S : Set E))
    (req : E → Bool → RescueRequirement) (hd : 0 < d) (hq : 0 < q) (ht : 0 ≤ t)
    (hlower : ∀ e ∈ S, q/2 ≤ ∑ a : Bool, (1/2 : ℝ)*requirementOrdinaryPart (req e a) q r)
    (htrigger : ∀ e ∈ S,
      0 ≤ (∑ a : Bool, (1/2 : ℝ)*requirementTriggerPart (req e a) t) ∧
      (∑ a : Bool, (1/2 : ℝ)*requirementTriggerPart (req e a) t) ≤ t/2)
    (hphys : 2*(S.card : ℝ) ≤ d+1) :
    (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      requirementBankPolynomial (bankQ d) q t r (fun e => req e (η (row e))) S) ≤
    rescueBankInflation d q t S.card *
      ∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
        ∏ e ∈ S, requirementMajorant (req e (η (row e))) q (t/d) r := by
  rw [requirementBankPolynomial_uniform_average (bankQ d) q t r row S hinj req,uniform_coordinate_product row S hinj (fun e a => requirementMajorant (req e a) q (t/d) r)]
  have h := rescue_bank_polynomial_bound d (q/2) (t/2)
    (fun e => ∑ a : Bool, (1/2 : ℝ)*requirementOrdinaryPart (req e a) q r)
    (fun e => ∑ a : Bool, (1/2 : ℝ)*requirementTriggerPart (req e a) t)
    S hd (by positivity) (by positivity) hlower htrigger hphys
  rw [rescueBankInflation_half d q t S.card hd hq ht] at h
  simp only [requirement_mean_parts] at h
  exact h

end PoissonReserve.R019
