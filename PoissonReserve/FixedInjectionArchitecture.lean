module

public import PoissonReserve.MarkedRowExpectation


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V Ω : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V] [Fintype Ω]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

/-- An arbitrary finite randomized continuation of the prescribed marked latent law,
using only its canonical injections and preserving the base sample and bank marks. -/
structure FixedInjectionLaw (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  latent : Ω → MarkedBankSample B R V
  output : Ω → Finset E
  probability : probabilityWeights weight
  latentLaw : ∀ x, observationMass weight latent x = markedJointWeight net emb x
  compatible : lawCompatible (physicalCompatible net.toPhysicalIncidence) weight output
  canonical : ∀ ω, weight ω ≠ 0 → ∀ e ∈ output ω, physicalCanonical net (latent ω).1.1 e
  containsBase : ∀ ω, weight ω ≠ 0 → markedBaseEdges net (latent ω).1 ⊆ output ω
  preservesMarks : ∀ ω, weight ω ≠ 0 → output ω ∩ markedBankEdges net emb (latent ω).2 =
    markedBaseEdges net (latent ω).1 ∩ markedBankEdges net emb (latent ω).2

theorem fixedInjectionLaw_row_bound (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (law : FixedInjectionLaw net emb Ω)
    (d : ℝ) (hd : 5 ≤ d) (r : R) (hr : net.rowShared r = true) :
    (∑ ω, law.weight ω * ((physicalRowSlice net r (law.output ω)).card : ℝ)) ≤
      ∑ ω : MarkedRescueSample B R V, markedPathWeight net emb d 1 ω *
        ((physicalRowSlice net r (markedPathOutput net emb ω)).card : ℝ) := by
  rw [markedPath_full_row_expectation net emb d hd r hr]
  calc
    _ ≤ ∑ ω, law.weight ω *
      ((physicalRowSlice net r (markedRescueOutput net emb (law.latent ω).1 (law.latent ω).2 (fun _ => true))).card : ℝ) := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hω : law.weight ω = 0
      · simp only [hω,zero_mul,le_refl]
      · apply mul_le_mul_of_nonneg_left _ (law.probability.1 ω)
        exact_mod_cast markedArchitecture_row_card_le_full net emb (law.latent ω).1 (law.latent ω).2 r hr
          (law.output ω) (law.compatible ω hω) (law.canonical ω hω)
          (by rw [law.preservesMarks ω hω]; exact Finset.inter_subset_left)
    _ = _ := by
      rw [observationMass_weighted_sum law.weight law.latent
        (fun x : MarkedBankSample B R V => ((physicalRowSlice net r
          (markedRescueOutput net emb x.1 x.2 (fun _ => true))).card : ℝ))]
      simp_rw [law.latentLaw]

theorem fixedInjectionLaw_uniform_bound (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (law : FixedInjectionLaw net emb Ω)
    (d p q : ℝ) (hd : 5 ≤ d) (e : E) (j : B) (hj : net.requester e = some j)
    (hp : ∀ f ∈ physicalRowEdges net (net.row e), marginalMass law.weight law.output f = p)
    (hq : ∀ f ∈ physicalRowEdges net (net.row e),
      marginalMass (markedPathWeight net emb d 1) (markedPathOutput net emb) f = q) : p ≤ q := by
  have hr : net.rowShared (net.row e) = true := by
    simpa only [hj,Option.isSome_some] using (net.requesterShared e).symm
  have hb := fixedInjectionLaw_row_bound net emb law d hd (net.row e) hr
  rw [physicalRowSlice_expectation,physicalRowSlice_expectation] at hb
  have hl : (∑ f ∈ physicalRowEdges net (net.row e), marginalMass law.weight law.output f) = 4*p := by
    rw [Finset.sum_congr rfl (fun f hf => hp f hf)]
    simp only [Finset.sum_const,physicalRowEdges_shared_card net e j hj,nsmul_eq_mul,Nat.cast_ofNat]
  have hright : (∑ f ∈ physicalRowEdges net (net.row e),
      marginalMass (markedPathWeight net emb d 1) (markedPathOutput net emb) f) = 4*q := by
    rw [Finset.sum_congr rfl (fun f hf => hq f hf)]
    simp only [Finset.sum_const,physicalRowEdges_shared_card net e j hj,nsmul_eq_mul,Nat.cast_ofNat]
  rw [hl,hright] at hb
  linarith

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem markedPath_latent_marginal (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d t : ℝ) (hd : 5 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (x : MarkedBankSample B R V) :
    observationMass (markedPathWeight net emb d t) Prod.fst x = markedJointWeight net emb x := by
  have hn := (clockBinaryWeight_probability (rescueActivationRate net d t)
    (fun r => (rescueActivationRate_bounds net d t hd ht ht1 r).1)
    (fun r => (rescueActivationRate_bounds net d t hd ht ht1 r).2)).2
  unfold observationMass markedPathWeight
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.mul_sum,hn,mul_one]

def markedPathFixedInjectionLaw (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (d t : ℝ) (hd : 5 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    FixedInjectionLaw net emb (MarkedRescueSample B R V) where
  weight := markedPathWeight net emb d t
  latent := Prod.fst
  output := markedPathOutput net emb
  probability := markedPathWeight_probability net emb d t hd ht ht1
  latentLaw := markedPath_latent_marginal net emb d t hd ht ht1
  compatible := markedPath_lawCompatible net emb d t
  canonical ω _ e he := (markedRescue_mem_iff net emb ω.1.1 ω.1.2 ω.2 e).1 he |>.1
  containsBase ω _ := markedRescue_preserves_base net emb ω.1.1 ω.1.2 ω.2
  preservesMarks ω _ := markedRescue_preserves_marks net emb ω.1.1 ω.1.2 ω.2

end PoissonReserve.R019
