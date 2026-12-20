module

public import PoissonReserve.MarkedRedirectionSampler
public import PoissonReserve.MarkedCandidateMean


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype B] [Fintype V] [DecidableEq B]
  [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

def redirectionCandidateBankMean (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (rate : ℝ) (p : B × Bool) : ℝ :=
  ∑ σ, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
    rowTargetMass (markedRedirectionRowPlan net emb θ σ (canonicalRequestKey net θ.1 p).1) rate
      (canonicalRequestKey net θ.1 p).2

theorem redirectionCandidateBankMean_own (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (rate : ℝ) (p : B × Bool)
    (hc : θ.2.2 (canonicalRequestKey net θ.1 p).1 = (canonicalRequestKey net θ.1 p).2) :
    redirectionCandidateBankMean net emb θ rate p =
      if θ.2.1 p.1 then 1 else 1 - 1/((Fintype.card V : ℝ)-1) := by
  have ha := markedRowAvailable_at net θ.1 p
  have hnorm := (markedBankWeight_probability (markedOwnedColumnData net emb θ) Finset.univ).2
  have hpoint : ∀ σ, rowTargetMass (markedRedirectionRowPlan net emb θ σ (canonicalRequestKey net θ.1 p).1) rate
      (canonicalRequestKey net θ.1 p).2 =
      if decide (canonicalBankHit net emb θ.1 σ p) && !(θ.2.1 p.1) then 0 else 1 := by
    intro σ
    unfold markedRedirectionRowPlan
    rw [hc, rowTargetMass_own _ _ _ _ _ _ ha, markedRowBank_at, markedRowOpened_at]
  unfold redirectionCandidateBankMean
  simp_rw [hpoint]
  cases hg : θ.2.1 p.1 with
  | true => simpa [hg] using hnorm
  | false =>
      simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, decide_eq_true_eq]
      rw [weighted_complement_scaled _ _ 1 hnorm, one_mul]
      rw [← candidateBankHitMass_sum net emb θ p]
      rw [candidateBankHitMass_closed net emb θ p hg]

theorem redirectionCandidateBankMean_opposite_absent (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (rate : ℝ) (p : B × Bool)
    (hc : θ.2.2 (canonicalRequestKey net θ.1 p).1 = !(canonicalRequestKey net θ.1 p).2)
    (ho : markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1 (!(canonicalRequestKey net θ.1 p).2) = false) :
    redirectionCandidateBankMean net emb θ rate p =
      rate *
        (1 - 1/((Fintype.card V : ℝ)-1) -
          (if (!p.2) ∈ markedOccupied net θ p.1 then (1 : ℝ) else 0) /
            (((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3))) := by
  have ha := markedRowAvailable_at net θ.1 p
  have hnorm := (markedBankWeight_probability (markedOwnedColumnData net emb θ) Finset.univ).2
  have hp : p.2 ∉ markedOccupied net θ p.1 := by
    apply markedOccupied_excludes_opposite_category net θ p
    rw [hc]
    cases hs : (canonicalRequestKey net θ.1 p).2 <;> decide
  have hpoint : ∀ σ, rowTargetMass (markedRedirectionRowPlan net emb θ σ (canonicalRequestKey net θ.1 p).1) rate
      (canonicalRequestKey net θ.1 p).2 =
      if canonicalBankHit net emb θ.1 σ p then 0
      else rate := by
    intro σ
    unfold markedRedirectionRowPlan
    rw [hc, rowTargetMass_opposite_absent _ _ _ _ _ _ ha ho, markedRowBank_at]
    simp only [decide_eq_true_eq,Bool.false_eq_true,ite_false]
  unfold redirectionCandidateBankMean
  simp_rw [hpoint]
  rw [weighted_complement_scaled _ _ _ hnorm]
  rw [← candidateBankHitMass_sum net emb θ p]
  rw [candidateBankHitMass_unoccupied net emb θ p hp]
  ring


omit [DecidableEq B] [Nonempty (BankState V)] in
theorem redirectionCandidateBankMean_opposite_present (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (rate : ℝ) (p : B × Bool)
    (hc : θ.2.2 (canonicalRequestKey net θ.1 p).1 = !(canonicalRequestKey net θ.1 p).2)
    (ho : markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1 (!(canonicalRequestKey net θ.1 p).2) = true) :
    redirectionCandidateBankMean net emb θ rate p = 0 := by
  have ha := markedRowAvailable_at net θ.1 p
  unfold redirectionCandidateBankMean
  apply Finset.sum_eq_zero
  intro σ _
  unfold markedRedirectionRowPlan
  rw [hc,rowTargetMass_opposite_present _ _ _ _ _ _ ha ho]
  simp

end PoissonReserve.R019
