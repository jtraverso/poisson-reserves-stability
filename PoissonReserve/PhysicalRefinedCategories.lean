module

public import PoissonReserve.RequirementBankRefined
public import PoissonReserve.PhysicalCategoryProducts
public import PoissonReserve.RescueNormalizedCost


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

omit [Fintype E] [DecidableEq B] in
set_option maxHeartbeats 2000000 in
theorem physical_requirement_refined_categories (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (u : B → InjectionState) (g : B → Bool) (hu : ∀ e ∈ S,physicalCanonical net u e)
    (d q t r : ℝ) (hd : 0 < d) (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hphys : 2*(S.card : ℝ) ≤ d+1) :
    (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      requirementBankPolynomial (bankQ d) q t r (physicalRescueRequirement net (u,(g,η))) S) ≤
    rescueBankInflation d q t S.card *
      ∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
        ∏ e ∈ S, requirementMajorant (physicalRescueRequirement net (u,(g,η)) e) q (t/d) r := by
  let req : E → Bool → RescueRequirement := fun e a =>
    physicalRescueRequirement net (u,(g,fun _ => a)) e
  have hinj : Set.InjOn net.row (↑S : Set E) := by
    intro e he f hf hef
    by_contra hne
    exact (hS e he f hf hne).1 hef
  apply requirementBankPolynomial_refined_bound d q t r net.row S hinj req hd hq ht
  · intro e he
    exact requirement_ordinary_mean_lower (net.rowShared (net.row e))
      (markedRowAvailable net u (net.row e))
      (markedRowOpened net (u,(g,fun _ => false)) (net.row e)) (net.label e) q r
      (marked_own_available net u e (hu e he)) hq.le hq1 hr
  · intro e he
    exact requirement_trigger_mean_bounds (net.rowShared (net.row e))
      (markedRowAvailable net u (net.row e))
      (markedRowOpened net (u,(g,fun _ => false)) (net.row e)) (net.label e) t
      (marked_own_available net u e (hu e he)) ht
  · exact hphys

def physicalRequirementBankAverage (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (d q t r : ℝ) : ℝ := by
  classical
  exact ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
    (if ∀ e ∈ S,physicalCanonical net θ.1 e then
      requirementBankPolynomial (bankQ d) q t r (physicalRescueRequirement net θ) S else 0)

omit [Fintype E] [DecidableEq E] in
theorem auxiliary_average_disintegrate (F : MarkedAuxiliary B R → ℝ) :
    (∑ θ : MarkedAuxiliary B R,markedAuxiliaryWeight θ*F θ) =
    ∑ u : B → InjectionState, ∑ g : B → Bool,
      (injectionProductWeight u * productChoiceWeight (fun _b : B => bernoulliGateWeight) g) *
      ∑ η : R → Bool,productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η * F (u,(g,η)) := by
  unfold markedAuxiliaryWeight
  simp_rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro η _
  simp only [productChoiceWeight,bernoulliGateWeight]
  ring

omit [Fintype E] [DecidableEq E] in
theorem auxiliary_injection_gate_nonneg (u : B → InjectionState) (g : B → Bool) :
    0 ≤ injectionProductWeight u * productChoiceWeight (fun _b : B => bernoulliGateWeight) g := by
  apply mul_nonneg (injectionProductWeight_probability.1 u)
  exact Finset.prod_nonneg (fun b _ => bernoulliGateWeight_nonneg (g b))

theorem physical_requirement_refined_average (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (d q t r : ℝ) (hd : 0 < d) (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hphys : 2*(S.card : ℝ) ≤ d+1) :
    physicalRequirementBankAverage net S d q t r ≤
      rescueBankInflation d q t S.card * physicalRequirementMajorantAverage net S q (t/d) r := by
  classical
  unfold physicalRequirementBankAverage physicalRequirementMajorantAverage
  rw [auxiliary_average_disintegrate,auxiliary_average_disintegrate,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  by_cases hu : ∀ e ∈ S,physicalCanonical net u e
  · simp only [ite_eq_left hu]
    have h := physical_requirement_refined_categories net S hS u g hu d q t r hd hq hq1 ht hr hphys
    calc
      _ ≤ (injectionProductWeight u * productChoiceWeight (fun _b : B => bernoulliGateWeight) g) *
          (rescueBankInflation d q t S.card *
            ∑ η : R → Bool,productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
              ∏ e ∈ S,requirementMajorant (physicalRescueRequirement net (u,(g,η)) e) q (t/d) r) :=
        mul_le_mul_of_nonneg_left h (auxiliary_injection_gate_nonneg u g)
      _ = _ := by ring
  · simp only [ite_eq_right hu,mul_zero,Finset.sum_const_zero,le_refl]

end PoissonReserve.R019
