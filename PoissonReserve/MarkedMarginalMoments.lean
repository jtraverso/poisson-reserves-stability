module

public import PoissonReserve.MarkedCandidateBitMean
public import PoissonReserve.MarkedCandidateAvailability
public import PoissonReserve.MarkedRescueLaw
public import PoissonReserve.RescueScalarDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

section Generic
variable {Ω : Type*} [Fintype Ω]

theorem weighted_bool_split (μ : Ω → ℝ) (P : Ω → Prop) [DecidablePred P]
    (z : Ω → Bool) (A C D : ℝ) :
    (∑ ω, if P ω then μ ω * (A + if z ω then C else D) else 0) =
      A * (∑ ω, if P ω then μ ω else 0) +
      C * (∑ ω, if P ω ∧ z ω = true then μ ω else 0) +
      D * (∑ ω, if P ω ∧ z ω = false then μ ω else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hp : P ω <;> cases z ω <;> simp [hp] <;> ring

end Generic

variable {E B R V : Type*} [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

def candidateInjectionMean (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d t : ℝ) (e : E) : ℝ :=
  ∑ u : B → InjectionState,
    if injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e
    then injectionProductWeight u * candidateBitsMean net emb u
      (rescueActivationRate net d t (net.row e)) (net.source e,columnBool (net.column e)) else 0

theorem candidateBitsMean_shared (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (t : ℝ) (e : E) (j : B)
    (hj : net.requester e = some j)
    (hu : injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e) :
    candidateBitsMean net emb u (rescueActivationRate net ((Fintype.card V : ℝ)-1) t (net.row e))
      (net.source e,columnBool (net.column e)) =
      1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
      if physicalOmittedAt net.toPhysicalIncidence u e then R016.gainFactor ((Fintype.card V : ℝ)-1)/2
      else t/(8*((Fintype.card V : ℝ)-1)) := by
  have he := (canonicalEdge_eq_iff net u e).2 hu
  have hs : net.rowShared (net.row e) = true := by
    simpa only [hj, Option.isSome_some] using (net.requesterShared e).symm
  rw [candidateBitsMean_formula, markedOpposite_available]
  simp only [canonicalRequestKey, he, rescueActivationRate, hs, ite_true]
  cases physicalOmittedAt net.toPhysicalIncidence u e <;> simp
  ring

theorem candidateBitsMean_private (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (d t : ℝ) (e : E)
    (hj : net.requester e = none)
    (hu : injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e) :
    candidateBitsMean net emb u (rescueActivationRate net d t (net.row e))
      (net.source e,columnBool (net.column e)) =
      1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
      rescuePrivateClock d t / 2 * R016.gainFactor ((Fintype.card V : ℝ)-1) := by
  have he := (canonicalEdge_eq_iff net u e).2 hu
  have hs : net.rowShared (net.row e) = false := by
    simpa only [hj, Option.isSome_none] using (net.requesterShared e).symm
  rw [candidateBitsMean_formula, markedOpposite_available]
  simp only [canonicalRequestKey, he, physicalOmittedAt, hj, Bool.not_true, Bool.false_eq_true,
    ite_false, rescueActivationRate, hs]

theorem candidateInjectionMean_shared (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (t : ℝ) (e : E) (j : B)
    (hj : net.requester e = some j) :
    candidateInjectionMean net emb ((Fintype.card V : ℝ)-1) t e =
      rescuePathMarginal ((Fintype.card V : ℝ)-1) t := by
  unfold candidateInjectionMean
  have heq : (fun u : B → InjectionState =>
      if injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e
      then injectionProductWeight u * candidateBitsMean net emb u
        (rescueActivationRate net ((Fintype.card V : ℝ)-1) t (net.row e)) (net.source e,columnBool (net.column e)) else 0) =
    (fun u => if injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e
      then injectionProductWeight u * (1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
        if physicalOmittedAt net.toPhysicalIncidence u e then R016.gainFactor ((Fintype.card V : ℝ)-1)/2
        else t/(8*((Fintype.card V : ℝ)-1))) else 0) := by
    funext u
    by_cases hu : injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e
    · simp only [hu, ite_true, candidateBitsMean_shared net emb u t e j hj hu]
    · simp only [hu, ite_false]
  rw [heq, weighted_bool_split,
    canonical_available_mass net.toPhysicalIncidence e,
    canonical_available_other_omitted_mass net.toPhysicalIncidence e j hj,
    canonical_available_other_available_mass net.toPhysicalIncidence e j hj]
  unfold rescuePathMarginal R016.endpointMarginal R016.gainFactor
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem candidateInjectionMean_private (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (t : ℝ) (e : E)
    (hj : net.requester e = none) (hd : 5 ≤ (Fintype.card V : ℝ)-1) :
    candidateInjectionMean net emb ((Fintype.card V : ℝ)-1) t e =
      rescuePathMarginal ((Fintype.card V : ℝ)-1) t := by
  let d : ℝ := (Fintype.card V : ℝ)-1
  have hd0 : d ≠ 0 := by dsimp only [d]; linarith
  have hL : R016.gainFactor d ≠ 0 := by
    have hh := R016.gain_lower_bound d hd
    linarith
  have heq : candidateInjectionMean net emb d t e =
      (1/2 - 1/(8*d) + rescuePrivateClock d t/2*R016.gainFactor d) *
      (∑ u : B → InjectionState, if injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e
        then injectionProductWeight u else 0) := by
    unfold candidateInjectionMean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e
    · rw [ite_eq_left hu, ite_eq_left hu, candidateBitsMean_private net emb u d t e hj hu]
      ring
    · simp only [hu, ite_false, mul_zero]
  change candidateInjectionMean net emb d t e = rescuePathMarginal d t
  rw [heq, canonical_available_mass net.toPhysicalIncidence e]
  unfold rescuePrivateClock
  have hc : (t/(6*d*R016.gainFactor d))/2*R016.gainFactor d = t/(12*d) := by
    field_simp
    ring
  simp_rw [add_div, add_mul]
  rw [hc]
  unfold rescuePathMarginal R016.endpointMarginal R016.gainFactor
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem candidateInjectionMean_exact (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (t : ℝ) (e : E)
    (hd : 5 ≤ (Fintype.card V : ℝ)-1) :
    candidateInjectionMean net emb ((Fintype.card V : ℝ)-1) t e =
      rescuePathMarginal ((Fintype.card V : ℝ)-1) t := by
  cases hj : net.requester e with
  | none => exact candidateInjectionMean_private net emb t e hj hd
  | some j => exact candidateInjectionMean_shared net emb t e j hj

end PoissonReserve.R019
