module

public import PoissonReserve.NormalizedBlockFactors


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

omit [Fintype B] in
theorem block_subset_capacities (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    (outgoingEdges net.source A b).card ≤ 2 ∧
    (outgoingEdges net.source A b).card+(incomingEdges net.requester A b).card ≤ 3 := by
  have h := blockAssignments_compatible net A b
  simpa [blockAssignments_card, blockIncomingRows_card] using And.intro h.1 h.2.1

theorem two_block_triple_inclusion (net : RedirectionIncidence E B)
    (hs : Fintype.card B = 2) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (A : Finset E) (hA : A.card = 3) :
    redirectionInclusion net h A ≤ (81/32)*((3+h)/18)^3 := by
  obtain ⟨b₀, b₁, hne, hB⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset B).card=2 by simpa using hs)
  have hc₀ := block_subset_capacities net A b₀
  have hc₁ := block_subset_capacities net A b₁
  have hout := outgoing_card_sum net A
  rw [hB, Finset.sum_pair hne, hA] at hout
  have hcases : ((outgoingEdges net.source A b₀).card=1 ∧ (outgoingEdges net.source A b₁).card=2) ∨
      ((outgoingEdges net.source A b₀).card=2 ∧ (outgoingEdges net.source A b₁).card=1) := by omega
  rw [redirectionInclusion_normalized net h h0, hA, hB, Finset.prod_pair hne]
  have hprod : normalizedBlockFactor (outgoingEdges net.source A b₀).card (incomingEdges net.requester A b₀).card h *
      normalizedBlockFactor (outgoingEdges net.source A b₁).card (incomingEdges net.requester A b₁).card h ≤ 81/32 := by
    rcases hcases with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · rw [h₀,h₁]
      have hsmall := normalizedBlockFactor_10_bound (incomingEdges net.requester A b₀).card h (by omega) h0 h1
      have hlarge := normalizedBlockFactor_20_bound (incomingEdges net.requester A b₁).card h (by omega) h0 h1
      have hm := mul_le_mul hsmall hlarge (normalizedBlockFactor_nonneg 2 _ h (by norm_num) h0) (by norm_num)
      norm_num at hm
      exact hm
    · rw [h₀,h₁]
      have hlarge := normalizedBlockFactor_20_bound (incomingEdges net.requester A b₀).card h (by omega) h0 h1
      have hsmall := normalizedBlockFactor_10_bound (incomingEdges net.requester A b₁).card h (by omega) h0 h1
      have hm := mul_le_mul hlarge hsmall (normalizedBlockFactor_nonneg 1 _ h (by norm_num) h0) (by norm_num)
      norm_num at hm
      exact hm
  nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ ((3+h)/18)^3 by positivity)]

theorem two_block_quadruple_inclusion (net : RedirectionIncidence E B)
    (hs : Fintype.card B = 2) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (A : Finset E) (hA : A.card = 4) :
    redirectionInclusion net h A ≤ (81/16)*((3+h)/18)^4 := by
  obtain ⟨b₀,b₁,hne,hB⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset B).card=2 by simpa using hs)
  have hc₀ := block_subset_capacities net A b₀
  have hc₁ := block_subset_capacities net A b₁
  have hout := outgoing_card_sum net A
  rw [hB, Finset.sum_pair hne, hA] at hout
  have h₀ : (outgoingEdges net.source A b₀).card=2 := by omega
  have h₁ : (outgoingEdges net.source A b₁).card=2 := by omega
  rw [redirectionInclusion_normalized net h h0, hA, hB, Finset.prod_pair hne, h₀,h₁]
  have hb₀ := normalizedBlockFactor_20_bound (incomingEdges net.requester A b₀).card h (by omega) h0 h1
  have hb₁ := normalizedBlockFactor_20_bound (incomingEdges net.requester A b₁).card h (by omega) h0 h1
  have hp := mul_le_mul hb₀ hb₁ (normalizedBlockFactor_nonneg 2 _ h (by norm_num) h0) (by norm_num)
  norm_num at hp
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ ((3+h)/18)^4 by positivity)]

/-- If the source represented once in a triple is private, its inclusion factor
is smaller than the general triple bound. -/
theorem two_block_private_triple_inclusion (net : RedirectionIncidence E B)
    (hs : Fintype.card B=2) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (x y z : E) (hxz : x≠z) (hsz : net.source z=net.source x)
    (hsy : net.source x≠net.source y) (hy : net.requester y=none) :
    redirectionInclusion net h {x,y,z} ≤ (27/16)*((3+h)/18)^3 := by
  have hxy : x≠y := by intro hxy; exact hsy (congrArg net.source hxy)
  have hyz : y≠z := by intro hyz; exact hsy (hsz.symm.trans (congrArg net.source hyz.symm))
  have hB : (Finset.univ : Finset B)={net.source x,net.source y} := by
    apply Eq.symm
    apply Finset.eq_univ_of_card
    simpa [hs] using Finset.card_pair hsy
  have ho₀ : (outgoingEdges net.source {x,y,z} (net.source x)).card=2 := by
    simp [outgoingEdges,Finset.filter_insert,Finset.filter_singleton,hsz,Ne.symm hsy,hxz]
  have ho₁ : (outgoingEdges net.source {x,y,z} (net.source y)).card=1 := by
    simp [outgoingEdges,Finset.filter_insert,Finset.filter_singleton,hsz,hsy]
  have hi₀ : (incomingEdges net.requester {x,y,z} (net.source x)).card=0 := by
    have hzloop : net.requester z≠some (net.source x) := by simpa [hsz] using net.noLoop z
    simp [incomingEdges,net.noLoop x,hzloop,hy]
  have hcap := block_subset_capacities net {x,y,z} (net.source y)
  have hA : ({x,y,z} : Finset E).card=3 := by simp [hxy,hxz,hyz]
  rw [redirectionInclusion_normalized net h h0,hA,hB,Finset.prod_pair hsy,ho₀,ho₁,hi₀,
    (normalizedBlockFactor_small h h0).2.1]
  have hb := normalizedBlockFactor_10_bound (incomingEdges net.requester {x,y,z} (net.source y)).card h
    (by omega) h0 h1
  have hp := mul_le_mul_of_nonneg_left hb (show 0≤((3+h)/18)^3*(3/2) by positivity)
  nlinarith

end PoissonReserve.R019
