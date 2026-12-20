module

public import PoissonReserve.MarkedCandidateBank


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

section Finite
variable {Ω : Type*} [Fintype Ω]

theorem weighted_complement_scaled (μ : Ω → ℝ) (A : Ω → Prop) [DecidablePred A]
    (c : ℝ) (hm : ∑ ω, μ ω = 1) :
    (∑ ω, μ ω * (if A ω then 0 else c)) = c * (1 - ∑ ω, if A ω then μ ω else 0) := by
  calc
    _ = c * ((∑ ω, μ ω) - ∑ ω, if A ω then μ ω else 0) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> ring
    _ = _ := by rw [hm]

theorem weighted_indicator_scaled (μ : Ω → ℝ) (A : Ω → Prop) [DecidablePred A] (c : ℝ) :
    (∑ ω, μ ω * (if A ω then c else 0)) = c * ∑ ω, if A ω then μ ω else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> ring

end Finite

variable {E B R V : Type*} [Fintype B] [Fintype V] [DecidableEq B]
  [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

def candidateBankMean (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (rate : ℝ) (p : B × Bool) : ℝ :=
  ∑ σ, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
    rowTargetMass (markedRowPlan net emb θ σ (canonicalRequestKey net θ.1 p).1) rate
      (canonicalRequestKey net θ.1 p).2

theorem candidateBankMean_own (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (rate : ℝ) (p : B × Bool)
    (hc : θ.2.2 (canonicalRequestKey net θ.1 p).1 = (canonicalRequestKey net θ.1 p).2) :
    candidateBankMean net emb θ rate p =
      if θ.2.1 p.1 then 1 else 1 - 1/((Fintype.card V : ℝ)-1) := by
  have ha := markedRowAvailable_at net θ.1 p
  have hnorm := (markedBankWeight_probability (markedOwnedColumnData net emb θ) Finset.univ).2
  have hpoint : ∀ σ, rowTargetMass (markedRowPlan net emb θ σ (canonicalRequestKey net θ.1 p).1) rate
      (canonicalRequestKey net θ.1 p).2 =
      if decide (canonicalBankHit net emb θ.1 σ p) && !(θ.2.1 p.1) then 0 else 1 := by
    intro σ
    unfold markedRowPlan
    rw [hc, rowTargetMass_own _ _ _ _ _ _ ha, markedRowBank_at, markedRowOpened_at]
  unfold candidateBankMean
  simp_rw [hpoint]
  cases hg : θ.2.1 p.1 with
  | true => simpa [hg] using hnorm
  | false =>
      simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, decide_eq_true_eq]
      rw [weighted_complement_scaled _ _ 1 hnorm, one_mul]
      rw [← candidateBankHitMass_sum net emb θ p]
      rw [candidateBankHitMass_closed net emb θ p hg]

theorem candidateBankMean_opposite_present (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (rate : ℝ) (p q : B × Bool)
    (hq : canonicalRequestKey net θ.1 q = ((canonicalRequestKey net θ.1 p).1, !(canonicalRequestKey net θ.1 p).2))
    (hc : θ.2.2 (canonicalRequestKey net θ.1 p).1 = !(canonicalRequestKey net θ.1 p).2) :
    candidateBankMean net emb θ rate p =
      if θ.2.1 q.1 then 0 else rate/((Fintype.card V : ℝ)-1) := by
  have ha := markedRowAvailable_at net θ.1 p
  have ho : markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1 (!(canonicalRequestKey net θ.1 p).2) = true :=
    decide_eq_true ⟨q,hq⟩
  have hs := oppositeRequest_shared net θ.1 p q hq
  have hgq : markedRowOpened net θ (canonicalRequestKey net θ.1 p).1 (!(canonicalRequestKey net θ.1 p).2) = θ.2.1 q.1 := by
    simpa only [hq] using markedRowOpened_at net θ q
  have hbq : ∀ σ, markedRowBank net emb θ σ (canonicalRequestKey net θ.1 p).1 (!(canonicalRequestKey net θ.1 p).2) =
      decide (canonicalBankHit net emb θ.1 σ q) := by
    intro σ
    simpa only [hq] using markedRowBank_at net emb θ σ q
  have hpoint : ∀ σ, rowTargetMass (markedRowPlan net emb θ σ (canonicalRequestKey net θ.1 p).1) rate
      (canonicalRequestKey net θ.1 p).2 =
      if decide (canonicalBankHit net emb θ.1 σ q) && !(θ.2.1 q.1) then rate else 0 := by
    intro σ
    unfold markedRowPlan
    rw [hc, rowTargetMass_opposite_present _ _ _ _ _ _ ha ho, hs, hgq, hbq]
    simp
  unfold candidateBankMean
  simp_rw [hpoint]
  cases hg : θ.2.1 q.1 with
  | true => simp
  | false =>
      simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, decide_eq_true_eq]
      rw [weighted_indicator_scaled]
      rw [← candidateBankHitMass_sum net emb θ q]
      rw [candidateBankHitMass_closed net emb θ q hg]
      ring


theorem candidateBankMean_opposite_absent (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (rate : ℝ) (p : B × Bool)
    (hc : θ.2.2 (canonicalRequestKey net θ.1 p).1 = !(canonicalRequestKey net θ.1 p).2)
    (ho : markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1 (!(canonicalRequestKey net θ.1 p).2) = false) :
    candidateBankMean net emb θ rate p =
      (if net.rowShared (canonicalRequestKey net θ.1 p).1 then 1 else rate) *
        (1 - 1/((Fintype.card V : ℝ)-1) -
          (if (!p.2) ∈ markedOccupied net θ p.1 then (1 : ℝ) else 0) /
            (((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3))) := by
  have ha := markedRowAvailable_at net θ.1 p
  have hnorm := (markedBankWeight_probability (markedOwnedColumnData net emb θ) Finset.univ).2
  have hp : p.2 ∉ markedOccupied net θ p.1 := by
    apply markedOccupied_excludes_opposite_category net θ p
    rw [hc]
    cases hs : (canonicalRequestKey net θ.1 p).2 <;> decide
  have hpoint : ∀ σ, rowTargetMass (markedRowPlan net emb θ σ (canonicalRequestKey net θ.1 p).1) rate
      (canonicalRequestKey net θ.1 p).2 =
      if canonicalBankHit net emb θ.1 σ p then 0
      else if net.rowShared (canonicalRequestKey net θ.1 p).1 then 1 else rate := by
    intro σ
    unfold markedRowPlan
    rw [hc, rowTargetMass_opposite_absent _ _ _ _ _ _ ha ho, markedRowBank_at]
    simp only [decide_eq_true_eq]
  unfold candidateBankMean
  simp_rw [hpoint]
  rw [weighted_complement_scaled _ _ _ hnorm]
  rw [← candidateBankHitMass_sum net emb θ p]
  rw [candidateBankHitMass_unoccupied net emb θ p hp]
  ring

end PoissonReserve.R019
