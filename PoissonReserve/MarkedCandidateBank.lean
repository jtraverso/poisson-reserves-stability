module

public import PoissonReserve.MarkedCandidateGeometry
public import PoissonReserve.MarkedBankMarginals
public import PoissonReserve.RescueRowAverages


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype B] [Fintype V] [DecidableEq B]
  [DecidableEq V] [Nonempty (BankState V)]

def candidateBankHitMass (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (p : B × Bool) : ℝ :=
  markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ (fun σ => canonicalBankHit net emb θ.1 σ p)


omit [DecidableEq B] [Nonempty (BankState V)] in
theorem candidateBankHitMass_sum (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (p : B × Bool) :
    candidateBankHitMass net emb θ p = ∑ σ,
      if canonicalBankHit net emb θ.1 σ p then markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ else 0 := by
  classical
  unfold candidateBankHitMass markedBankEventMass
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hh : canonicalBankHit net emb θ.1 σ p <;> simp [hh]

theorem candidateBankHitMass_closed (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (p : B × Bool)
    (hg : θ.2.1 p.1 = false) : candidateBankHitMass net emb θ p = 1/((Fintype.card V : ℝ)-1) := by
  have h := markedBank_hit_empty (markedOwnedColumnData net emb θ) p.1 p.2
    (emb.rowVertex (net.row (canonicalEdge net θ.1 p.1 p.2)))
    (markedOccupied_empty_of_closed net θ p.1 hg) (fun j c => emb.disjoint _ j c)
  exact h

theorem candidateBankHitMass_unoccupied (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (p : B × Bool)
    (hp : p.2 ∉ markedOccupied net θ p.1) :
    candidateBankHitMass net emb θ p = 1/((Fintype.card V : ℝ)-1) +
      (if (!p.2) ∈ markedOccupied net θ p.1 then (1 : ℝ) else 0) /
        (((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3)) := by
  have hocc := bool_finset_excluding (markedOccupied net θ p.1) p.2 hp
  by_cases ho : (!p.2) ∈ markedOccupied net θ p.1
  · rw [ite_eq_left ho] at hocc
    have har : emb.rowVertex (net.row (canonicalEdge net θ.1 p.1 p.2)) ≠
        (markedOwnedColumnData net emb θ).row p.1 (!p.2) := by
      intro he
      exact canonical_rows_distinct net θ.1 p (emb.rowVertex.injective he)
    have hh := markedBank_hit_singleton (markedOwnedColumnData net emb θ) p.1 (!p.2)
      (emb.rowVertex (net.row (canonicalEdge net θ.1 p.1 p.2))) hocc har (fun j c => emb.disjoint _ j c)
    simpa only [candidateBankHitMass, canonicalBankHit, markedOwnedColumnData,
      Bool.not_not, ite_eq_left ho] using hh
  · rw [ite_eq_right ho] at hocc
    have hh := markedBank_hit_empty (markedOwnedColumnData net emb θ) p.1 p.2
      (emb.rowVertex (net.row (canonicalEdge net θ.1 p.1 p.2))) hocc (fun j c => emb.disjoint _ j c)
    simpa only [candidateBankHitMass, canonicalBankHit, markedOwnedColumnData,
      ite_eq_right ho, zero_div, add_zero] using hh

end PoissonReserve.R019
