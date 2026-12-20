module

public import PoissonReserve.PhysicalRowAverages


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

omit [Fintype E] [DecidableEq B] in
/-- Independent category choices factor over compatible physical rows and give
exactly one half of the concrete gate factor for each requested edge. -/
theorem physical_requirement_category_product (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (u : B→InjectionState) (g : B→Bool) (hu : ∀e∈S,physicalCanonical net u e)
    (q c r : ℝ) :
    (∑η : R→Bool,productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      ∏e∈S,requirementMajorant (physicalRescueRequirement net (u,(g,η)) e) q c r) =
      (1/2 : ℝ)^S.card *
        ∏e : S,rescueGateFactor (restrictIncidence net.toPhysicalIncidence S hS) u q (1-q) c r e g := by
  let f : E→Bool→ℝ := fun e a =>
    requirementMajorant (physicalRescueRequirement net (u,(g,fun _ => a)) e) q c r
  have hinj : Set.InjOn net.row (↑S : Set E) := by
    intro e he f hf hef
    by_contra hne
    exact (hS e he f hf hne).1 hef
  change (∑η : R→Bool,productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
    ∏e∈S,f e (η (net.row e))) = _
  rw [uniform_coordinate_product net.row S hinj f]
  rw [←Finset.prod_coe_sort S (fun e => ∑a : Bool,(1/2 : ℝ)*f e a)]
  have hrow (e : S) : (∑a : Bool,(1/2 : ℝ)*f e.val a)=
      (1/2 : ℝ)*rescueGateFactor (restrictIncidence net.toPhysicalIncidence S hS) u q (1-q) c r e g :=
    physical_requirement_category_average net S hS u g e (hu e.val e.property) q c r
  simp_rw [hrow]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe]

/-- The concrete auxiliary average after the bank has been majorized, with the
necessary canonical-injection guard retained explicitly. -/
def physicalRequirementMajorantAverage (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (q c r : ℝ) : ℝ := by
  classical
  exact ∑θ : MarkedAuxiliary B R,markedAuxiliaryWeight θ *
    (if ∀e∈S,physicalCanonical net θ.1 e then
      ∏e∈S,requirementMajorant (physicalRescueRequirement net θ e) q c r else 0)

/-- Averaging the actual categories, Bernoulli gates and six uniform injections
is exactly the gate average used by the Finner comparison. -/
theorem physical_requirement_auxiliary_average (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (q c r : ℝ) :
    physicalRequirementMajorantAverage net S q c r =
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS) q (1-q) c r := by
  classical
  unfold physicalRequirementMajorantAverage rescueGateAverage
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type]
  by_cases hu : ∀e∈S,physicalCanonical net u e
  · have hr : realizesSupport (restrictIncidence net.toPhysicalIncidence S hS) u :=
      fun e => hu e.val e.property
    rw [ite_eq_left hr]
    simp only [ite_eq_left hu]
    unfold gateExpectation ReadTwo.independentMean
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    have hcat := physical_requirement_category_product net S hS u g hu q c r
    have hw : productChoiceWeight (fun _p : B => fun z : Bool => if z then (3/4 : ℝ) else 1/4) g=
        ∏b,bernoulliGateWeight (g b) := rfl
    calc
      _ = (injectionProductWeight u * ∏b,bernoulliGateWeight (g b)) *
          (∑η : R→Bool,productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
            ∏e∈S,requirementMajorant (physicalRescueRequirement net (u,(g,η)) e) q c r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro η _
        unfold markedAuxiliaryWeight
        rw [hw]
        ring
      _ = _ := by
        rw [hcat]
        simp only [Fintype.card_coe]
        ring
  · have hr : ¬realizesSupport (restrictIncidence net.toPhysicalIncidence S hS) u := by
      intro hr
      exact hu (fun e he => hr ⟨e,he⟩)
    rw [ite_eq_right hr]
    simp only [ite_eq_right hu,mul_zero,Finset.sum_const_zero]

end PoissonReserve.R019
