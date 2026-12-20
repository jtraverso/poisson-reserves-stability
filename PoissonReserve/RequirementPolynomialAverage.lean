module

public import PoissonReserve.RequirementPolynomial
public import PoissonReserve.RequirementBankPolynomial
public import PoissonReserve.SubsetTransformAverages


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
variable {E R : Type*} [DecidableEq E] [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
theorem requirementBankPolynomial_as_transform (c : ℕ → ℝ) (q t r : ℝ)
    (req : E → RescueRequirement) (S : Finset E) :
    requirementBankPolynomial c q t r req S =
      subsetTransform c (fun e => requirementOrdinaryPart (req e) q r)
        (fun e => requirementTriggerPart (req e) t) S 0 := by
  exact (requirement_transform c req q t r S).symm

set_option maxHeartbeats 4000000 in
theorem requirementBankPolynomial_uniform_average (c : ℕ → ℝ) (q t r : ℝ)
    (row : E → R) (S : Finset E) (hinj : Set.InjOn row (↑S : Set E))
    (req : E → Bool → RescueRequirement) :
    (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      requirementBankPolynomial c q t r (fun e => req e (η (row e))) S) =
    subsetTransform c (fun e => ∑ a : Bool, (1/2 : ℝ)*requirementOrdinaryPart (req e a) q r)
      (fun e => ∑ a : Bool, (1/2 : ℝ)*requirementTriggerPart (req e a) t) S 0 := by
  calc
    _ = ∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
        subsetTransform c (fun e => requirementOrdinaryPart (req e (η (row e))) q r)
          (fun e => requirementTriggerPart (req e (η (row e))) t) S 0 := by
      apply Finset.sum_congr rfl
      intro η _
      exact congrArg (fun z => productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η * z)
        (requirementBankPolynomial_as_transform c q t r (fun e => req e (η (row e))) S)
    _ = _ := subsetTransform_uniform_average c row S hinj
      (fun e a => requirementOrdinaryPart (req e a) q r)
      (fun e a => requirementTriggerPart (req e a) t) 0

end PoissonReserve.R019
