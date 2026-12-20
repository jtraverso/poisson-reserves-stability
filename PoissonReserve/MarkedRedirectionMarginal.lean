module

public import PoissonReserve.MarkedRedirectionDisintegration
public import PoissonReserve.MarkedMarginalMoments


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

omit [DecidableEq E] in
theorem redirectionCandidateBitsMean_on_canonical (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (h : ℝ) (e : E)
    (hu : physicalCanonical net u e) :
    redirectionCandidateBitsMean net emb u (physicalRowRate net.toPhysicalIncidence h (net.row e))
      (net.source e,columnBool (net.column e)) =
      1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
      if physicalOmittedAt net.toPhysicalIncidence u e then
        physicalRowRate net.toPhysicalIncidence h (net.row e)/2 * R016.gainFactor ((Fintype.card V : ℝ)-1)
      else 0 := by
  have he := canonicalEdge_of_realized net u e hu
  rw [redirectionCandidateBitsMean_formula,markedOpposite_available]
  simp only [he]
  cases physicalOmittedAt net.toPhysicalIncidence u e <;> simp

/-- Exact marginal of R_h on the actual marked sample space. -/
theorem markedRedirection_marginal_exact (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (h : ℝ) (e : E) :
    marginalMass (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) e =
      R016.redirectionMarginal ((Fintype.card V : ℝ)-1) h := by
  rw [markedRedirection_singleton_bits]
  have heq : (fun u : B → InjectionState => if physicalCanonical net u e then injectionProductWeight u *
      redirectionCandidateBitsMean net emb u (physicalRowRate net.toPhysicalIncidence h (net.row e))
        (net.source e,columnBool (net.column e)) else 0) =
    (fun u => if physicalCanonical net u e then injectionProductWeight u *
      (1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
        if physicalOmittedAt net.toPhysicalIncidence u e then
          physicalRowRate net.toPhysicalIncidence h (net.row e)/2*R016.gainFactor ((Fintype.card V : ℝ)-1)
        else 0) else 0) := by
    funext u
    by_cases hu : physicalCanonical net u e
    · simp only [hu,ite_true,redirectionCandidateBitsMean_on_canonical net emb u h e hu]
    · simp only [hu,ite_false]
  rw [heq,weighted_bool_split]
  change (1/2 - 1/(8*((Fintype.card V : ℝ)-1))) *
      (∑ u : B → InjectionState, if injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e
        then injectionProductWeight u else 0) +
    physicalRowRate net.toPhysicalIncidence h (net.row e)/2*R016.gainFactor ((Fintype.card V : ℝ)-1) *
      (∑ u : B → InjectionState, if injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e ∧
        physicalOmittedAt net.toPhysicalIncidence u e = true then injectionProductWeight u else 0) +
      0 * _ = _
  rw [canonical_available_mass net.toPhysicalIncidence e,zero_mul,add_zero]
  cases hj : net.requester e with
  | none =>
      have hs : net.rowShared (net.row e) = false := by
        simpa only [hj,Option.isSome_none] using (net.requesterShared e).symm
      simp only [physicalOmittedAt,hj,and_true,physicalRowRate,hs,Bool.false_eq_true,ite_false]
      rw [canonical_available_mass net.toPhysicalIncidence e]
      unfold R016.redirectionMarginal
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
  | some j =>
      have hs : net.rowShared (net.row e) = true := by
        simpa only [hj,Option.isSome_some] using (net.requesterShared e).symm
      rw [canonical_available_other_omitted_mass net.toPhysicalIncidence e j hj]
      simp only [physicalRowRate,hs,ite_true]
      unfold R016.redirectionMarginal
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

end PoissonReserve.R019
