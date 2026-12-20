module

public import PoissonReserve.MarkedMarginalDisintegration
public import PoissonReserve.MarkedMarginalMoments
public import PoissonReserve.MarkedOriginalLaw


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

/-- Exact uniform marginal of the marked rescue path, derived from its finite sampler. -/
theorem markedPath_marginal_exact (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (t : ℝ) (e : E)
    (hd : 5 ≤ (Fintype.card V : ℝ)-1) :
    marginalMass (markedPathWeight net emb ((Fintype.card V : ℝ)-1) t) (markedPathOutput net emb) e =
      rescuePathMarginal ((Fintype.card V : ℝ)-1) t := by
  rw [markedInclusion_singleton_bits]
  change candidateInjectionMean net emb ((Fintype.card V : ℝ)-1) t e = _
  exact candidateInjectionMean_exact net emb t e hd

theorem markedInclusion_singleton_exact (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (t : ℝ) (e : E)
    (hd : 5 ≤ (Fintype.card V : ℝ)-1) :
    markedInclusion net emb ((Fintype.card V : ℝ)-1) t {e} =
      rescuePathMarginal ((Fintype.card V : ℝ)-1) t :=
  markedPath_marginal_exact net emb t e hd

theorem markedPath_endpoint_marginal (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (e : E)
    (hd : 5 ≤ (Fintype.card V : ℝ)-1) :
    marginalMass (markedPathWeight net emb ((Fintype.card V : ℝ)-1) 1) (markedPathOutput net emb) e =
      2/9 - 5/(72*((Fintype.card V : ℝ)-1)) -
        1/(48*((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3)) := by
  rw [markedPath_marginal_exact net emb 1 e hd]
  unfold rescuePathMarginal R016.endpointMarginal
  have he : ((Fintype.card V : ℝ)-1)-2 = (Fintype.card V : ℝ)-3 := by ring
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem markedPath_base_marginal (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (e : E)
    (hd : 5 ≤ (Fintype.card V : ℝ)-1) :
    marginalMass (markedPathWeight net emb ((Fintype.card V : ℝ)-1) 0) (markedPathOutput net emb) e =
      R016.endpointMarginal ((Fintype.card V : ℝ)-1) := by
  rw [markedPath_marginal_exact net emb 0 e hd]
  simp [rescuePathMarginal]

end PoissonReserve.R019
