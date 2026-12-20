module

public import PoissonReserve.FixedInjectionArchitecture
public import PoissonReserve.MarkedExactMarginal


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

variable {E B R V Ω : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V] [Fintype Ω]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

/-- Exact architecture ceiling for arbitrary finite randomized continuations of
our prescribed law. Only one physical shared row is required. -/
theorem fixedInjection_marginal_ceiling (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (law : FixedInjectionLaw net emb Ω)
    (p : ℝ) (hp : ∀ f, marginalMass law.weight law.output f = p)
    (e : E) (j : B) (hj : net.requester e = some j)
    (hd : 5 ≤ (Fintype.card V : ℝ)-1) : p ≤ rescuePathMarginal ((Fintype.card V : ℝ)-1) 1 := by
  exact fixedInjectionLaw_uniform_bound net emb law ((Fintype.card V : ℝ)-1) p
    (rescuePathMarginal ((Fintype.card V : ℝ)-1) 1) hd e j hj
    (fun f _ => hp f) (fun f _ => markedPath_marginal_exact net emb 1 f hd)

/-- The full-rescue sampler attains the ceiling, so this is a maximum. -/
theorem markedPath_architecture_optimal (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (e : E) (j : B) (hj : net.requester e = some j)
    (hd : 5 ≤ (Fintype.card V : ℝ)-1) :
    (∀ f, marginalMass (markedPathFixedInjectionLaw net emb ((Fintype.card V : ℝ)-1) 1 hd
      (by norm_num) (by norm_num)).weight
      (markedPathFixedInjectionLaw net emb ((Fintype.card V : ℝ)-1) 1 hd
        (by norm_num) (by norm_num)).output f = rescuePathMarginal ((Fintype.card V : ℝ)-1) 1) ∧
    (∀ (law : FixedInjectionLaw net emb Ω) (p : ℝ),
      (∀ f, marginalMass law.weight law.output f = p) → p ≤ rescuePathMarginal ((Fintype.card V : ℝ)-1) 1) := by
  constructor
  · intro f
    exact markedPath_marginal_exact net emb 1 f hd
  · intro law p hp
    exact fixedInjection_marginal_ceiling net emb law p hp e j hj hd

end PoissonReserve.R019
