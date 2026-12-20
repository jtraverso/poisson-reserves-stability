module

public import PoissonReserve.MarkedRequirementIntegration
public import PoissonReserve.MarkedCandidateBitMean
public import PoissonReserve.MarkedCandidateAvailability


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

instance {E B R : Type*} (net : CompletePhysicalIncidence E B R) (u : B → InjectionState) (e : E) :
    Decidable (physicalCanonical net u e) := by
  unfold physicalCanonical
  infer_instance

variable {E B R V : Type*} [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

omit [Fintype V] [DecidableEq B] in
theorem markedConditionalInclusion_singleton (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (d t : ℝ) (e : E) :
    markedConditionalInclusion net emb θ σ d t {e} =
      if physicalCanonical net θ.1 e then
        rowTargetMass (markedRowPlan net emb θ σ (net.row e))
          (rescueActivationRate net d t (net.row e)) (net.label e) else 0 := by
  by_cases hu : physicalCanonical net θ.1 e
  · rw [ite_eq_left hu]
    have heq : markedConditionalInclusion net emb θ σ d t {e} =
        ReadTwo.independentMean (fun r => binaryClockWeight (rescueActivationRate net d t r))
          (fun a => if rescueRowOutput (markedRowPlan net emb θ σ (net.row e)) (a (net.row e)) =
            some (net.label e) then 1 else 0) := by
      unfold markedConditionalInclusion inclusionMass ReadTwo.independentMean
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.singleton_subset_iff, markedRescue_mem_iff, hu, true_and, markedRowLabels]
      split_ifs <;> simp [clockBinaryWeight, productChoiceWeight]
    rw [heq, ReadTwo.independentMean_single _ (by intro r; simp [binaryClockWeight]) (net.row e)
      (fun a => if rescueRowOutput (markedRowPlan net emb θ σ (net.row e)) a = some (net.label e) then 1 else 0)]
    unfold ReadTwo.weightedMean rowTargetMass
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp_all
  · rw [ite_eq_right hu]
    unfold markedConditionalInclusion inclusionMass
    apply Finset.sum_eq_zero
    intro a _
    have hh : ¬ {e} ⊆ markedRescueOutput net emb θ σ a := by
      intro h
      exact hu ((markedRescue_mem_iff net emb θ σ a e).1 (h (Finset.mem_singleton_self e))).1
    exact ite_eq_right hh

theorem markedInclusion_singleton_aux (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (d t : ℝ) (e : E) :
    marginalMass (markedPathWeight net emb d t) (markedPathOutput net emb) e =
      ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        (if physicalCanonical net θ.1 e then candidateBankMean net emb θ
          (rescueActivationRate net d t (net.row e)) (net.source e, columnBool (net.column e)) else 0) := by
  have hd : marginalMass (markedPathWeight net emb d t) (markedPathOutput net emb) e =
      ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        ∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
          markedConditionalInclusion net emb θ σ d t {e} := by
    unfold marginalMass inclusionMass markedPathWeight markedJointWeight
      markedConditionalInclusion inclusionMass markedPathOutput
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro θ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp [mul_assoc]
  rw [hd]
  apply Finset.sum_congr rfl
  intro θ _
  congr 1
  simp_rw [markedConditionalInclusion_singleton]
  by_cases hu : physicalCanonical net θ.1 e
  · simp only [hu, ite_true]
    have he := canonicalEdge_of_realized net θ.1 e hu
    simp only [candidateBankMean, canonicalRequestKey, he]
  · simp only [hu, ite_false, mul_zero, Finset.sum_const_zero]

omit [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem markedAuxiliary_conditional_mean (P : (B → InjectionState) → Prop) [DecidablePred P]
    (F : MarkedAuxiliary B R → ℝ) :
    (∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ * (if P θ.1 then F θ else 0)) =
      ∑ u : B → InjectionState, if P u then injectionProductWeight u *
        categoryExpectation (fun c => gateExpectation (fun g => F (u,(g,c)))) else 0 := by
  unfold markedAuxiliaryWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type]
  by_cases hu : P u
  · simp only [hu, ite_true]
    unfold categoryExpectation gateExpectation ReadTwo.independentMean
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    simp only [productChoiceWeight, bernoulliGateWeight]
    ring
  · simp only [hu, ite_false, mul_zero, Finset.sum_const_zero]

theorem markedInclusion_singleton_bits (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (d t : ℝ) (e : E) :
    marginalMass (markedPathWeight net emb d t) (markedPathOutput net emb) e =
      ∑ u : B → InjectionState, if physicalCanonical net u e then injectionProductWeight u *
        candidateBitsMean net emb u (rescueActivationRate net d t (net.row e))
          (net.source e, columnBool (net.column e)) else 0 := by
  rw [markedInclusion_singleton_aux]
  exact markedAuxiliary_conditional_mean (fun u => physicalCanonical net u e)
    (fun θ => candidateBankMean net emb θ (rescueActivationRate net d t (net.row e))
      (net.source e,columnBool (net.column e)))

end PoissonReserve.R019
