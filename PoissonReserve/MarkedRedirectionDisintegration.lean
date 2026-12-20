module

public import PoissonReserve.MarkedRedirectionLaw
public import PoissonReserve.MarkedRedirectionBitMean
public import PoissonReserve.MarkedMarginalDisintegration


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

def redirectionMarginalConditional (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (h : ℝ) (S : Finset E) : ℝ :=
  inclusionMass (clockBinaryWeight (physicalRowRate net.toPhysicalIncidence h))
    (markedRedirectionOutput net emb θ σ) S

omit [Fintype V] [DecidableEq B] in
theorem redirectionMarginalConditional_singleton (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (h : ℝ) (e : E) :
    redirectionMarginalConditional net emb θ σ h {e} =
      if physicalCanonical net θ.1 e then
        rowTargetMass (markedRedirectionRowPlan net emb θ σ (net.row e))
          (physicalRowRate net.toPhysicalIncidence h (net.row e)) (net.label e) else 0 := by
  by_cases hu : physicalCanonical net θ.1 e
  · rw [ite_eq_left hu]
    have heq : redirectionMarginalConditional net emb θ σ h {e} =
        ReadTwo.independentMean (fun r => binaryClockWeight (physicalRowRate net.toPhysicalIncidence h r))
          (fun a => if rescueRowOutput (markedRedirectionRowPlan net emb θ σ (net.row e)) (a (net.row e)) =
            some (net.label e) then 1 else 0) := by
      unfold redirectionMarginalConditional inclusionMass ReadTwo.independentMean
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.singleton_subset_iff, markedRedirection_mem_iff, hu, true_and, markedRedirectionRowLabels]
      split_ifs <;> simp [clockBinaryWeight, productChoiceWeight]
    rw [heq, ReadTwo.independentMean_single _ (by intro r; simp [binaryClockWeight]) (net.row e)
      (fun a => if rescueRowOutput (markedRedirectionRowPlan net emb θ σ (net.row e)) a = some (net.label e) then 1 else 0)]
    unfold ReadTwo.weightedMean rowTargetMass
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp_all
  · rw [ite_eq_right hu]
    unfold redirectionMarginalConditional inclusionMass
    apply Finset.sum_eq_zero
    intro a _
    have hh : ¬ {e} ⊆ markedRedirectionOutput net emb θ σ a := by
      intro h
      exact hu ((markedRedirection_mem_iff net emb θ σ a e).1 (h (Finset.mem_singleton_self e))).1
    exact ite_eq_right hh

theorem markedRedirection_singleton_aux (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (h : ℝ) (e : E) :
    marginalMass (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) e =
      ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        (if physicalCanonical net θ.1 e then redirectionCandidateBankMean net emb θ
          (physicalRowRate net.toPhysicalIncidence h (net.row e)) (net.source e, columnBool (net.column e)) else 0) := by
  have hd : marginalMass (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) e =
      ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        ∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
          redirectionMarginalConditional net emb θ σ h {e} := by
    unfold marginalMass inclusionMass markedRedirectionWeight markedJointWeight
      redirectionMarginalConditional inclusionMass markedRedirectionPathOutput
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
  simp_rw [redirectionMarginalConditional_singleton]
  by_cases hu : physicalCanonical net θ.1 e
  · simp only [hu, ite_true]
    have he := canonicalEdge_of_realized net θ.1 e hu
    simp only [redirectionCandidateBankMean, canonicalRequestKey, he]
  · simp only [hu, ite_false, mul_zero, Finset.sum_const_zero]

theorem markedRedirection_singleton_bits (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (h : ℝ) (e : E) :
    marginalMass (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) e =
      ∑ u : B → InjectionState, if physicalCanonical net u e then injectionProductWeight u *
        redirectionCandidateBitsMean net emb u (physicalRowRate net.toPhysicalIncidence h (net.row e))
          (net.source e, columnBool (net.column e)) else 0 := by
  rw [markedRedirection_singleton_aux]
  exact markedAuxiliary_conditional_mean (fun u => physicalCanonical net u e)
    (fun θ => redirectionCandidateBankMean net emb θ (physicalRowRate net.toPhysicalIncidence h (net.row e))
      (net.source e,columnBool (net.column e)))


end PoissonReserve.R019
