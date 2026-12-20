module

public import PoissonReserve.OptimizationRescueEndpoint
public import PoissonReserve.MarkedArchitectureOptimality


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R020
open R019

variable {E B R V Ω : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V] [Fintype Ω]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

/-- A Poisson law attaining the exact maximum over all fixed-injection
continuations, with no Poisson assumption on the competing law. -/
theorem markedArchitecture_poisson_optimum_91 (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d : ℕ) (hV : Fintype.card V=d+1)
    (hd : 5≤d) (hodd : d%2=1) (hs : 1≤Fintype.card B)
    (e : E) (j : B) (hj : net.requester e=some j) :
    probabilityWeights (markedPathWeight net emb d 1) ∧
    (∀ f, marginalMass (markedPathWeight net emb d 1) (markedPathOutput net emb) f = rescuePathMarginal d 1) ∧
    (∀ (b : E→ℝ), (∀ f,0≤b f) → ∀ k≤2*Fintype.card B,
      (generatingPolynomial (markedPathWeight net emb d 1) (markedPathOutput net emb) b).coeff k ≤
        ((rescuePathMarginal d 1*(∑f,b f))^k/(k.factorial : ℝ))*
          degreeProfile (1/(91*(Fintype.card B : ℝ))) k) ∧
    (∀ (law : FixedInjectionLaw net emb Ω) (p : ℝ),
      (∀ f, marginalMass law.weight law.output f=p) → p≤rescuePathMarginal d 1) := by
  refine ⟨markedPathWeight_probability net emb d 1 (by exact_mod_cast hd) (by norm_num) le_rfl,
    markedPath_marginal_nat net emb d hV hd 1, ?_, ?_⟩
  · intro b hb k hk
    exact markedPath_all_degrees_91 net emb d hV hd hodd hs 1 (by norm_num) le_rfl b hb k hk
  · intro law p hp
    have heq : (Fintype.card V : ℝ)-1=d := by rw [hV]; push_cast; ring
    have hcast : 5≤(Fintype.card V : ℝ)-1 := by rw [heq]; exact_mod_cast hd
    simpa only [heq] using fixedInjection_marginal_ceiling net emb law p hp e j hj hcast

end PoissonReserve.R020
