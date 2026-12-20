module

public import PoissonReserve.Paper1.TopologyExcess

/-!
# P3: price vectors and the capacity lines of the atlas

A price `(d,u,p,v₀,v₁,w,v_Q,v_B)` with credit `τ` gives each block a budget that is linear in its
incidence features. The flow terms cancel over the network, so the budgets add up to
`d s + w r + (u-w) a + v_Q Q + v_B B - τ p(A)`, the line used by the atlas (with `r = 2s - Δ`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

structure Price where
  d : ℝ
  u : ℝ
  p : ℝ
  v : Bool → ℝ
  w : ℝ
  vQ : ℝ
  vB : ℝ
  τ : ℝ

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] {o : Bool}

/-- Flow price charged to an output: that of its receiver's label, zero on private edges. -/
def outFlow (net : RedirectionIncidence E B) (lab : B → Bool) (v : Bool → ℝ) (e : E) : ℝ :=
  match net.requester e with
  | none => 0
  | some b => v (lab b)

/-- Pinned private outputs of a block. -/
def pinPrivate (net : RedirectionIncidence E B) (A : Finset E) (b : B) : ℕ :=
  (A.filter fun e => net.source e = b ∧ net.requester e = none).card

/-- Pinned shared outputs of a block. -/
def pinShared (net : RedirectionIncidence E B) (A : Finset E) (b : B) : ℕ :=
  (A.filter fun e => net.source e = b ∧ net.requester e ≠ none).card

open Classical in
/-- Local budget. Each block of a reciprocal pair carries half of `v_Q`. -/
def priceBudget (net : RedirectionIncidence E B) (π : Price) (lab : B → Bool) (A : Finset E)
    (b : B) : ℝ :=
  π.d + π.u * pinOut net A b + π.p * ((pinIn net A b : ℝ) - pinShared net A b) +
    ((∑ e ∈ Aᶜ with net.requester e = some b, π.v (lab b)) -
      ∑ e ∈ Aᶜ with net.source e = b, outFlow net lab π.v e) +
    π.w * ((Aᶜ.filter fun e => net.source e = b).card : ℝ) +
    (if b ∈ reciprocalBlocks net then π.vQ / 2 else 0) +
    (if b ∈ branchBlocks net then π.vB else 0) - π.τ * pinPrivate net A b

omit [Fintype E] in
theorem pinIn_sum_eq_shared (net : RedirectionIncidence E B) (A : Finset E) :
    (∑ b, pinIn net A b) = ∑ b, pinShared net A b := by
  have h1 : (∑ b, pinIn net A b) = (A.filter fun e => net.requester e ≠ none).card := by
    have h := incoming_private_card_sum net A
    have h2 : (A.filter fun e => net.requester e = none).card +
        (A.filter fun e => ¬ net.requester e = none).card = A.card :=
      Finset.card_filter_add_card_filter_not _
    unfold pinIn
    simp only [ne_eq]
    omega
  have h3 : (∑ b, pinShared net A b) = (A.filter fun e => net.requester e ≠ none).card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (A.filter fun e => net.requester e ≠ none) (Finset.univ : Finset B) net.source
    simp only [Finset.mem_univ, Finset.filter_true] at h
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold pinShared
    congr 1
    ext e
    simp only [Finset.mem_filter]
    tauto
  rw [h1, h3]

omit [Fintype E] in
theorem pinPrivate_sum (net : RedirectionIncidence E B) (A : Finset E) :
    (∑ b, pinPrivate net A b) = (A.filter fun e => net.requester e = none).card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (A.filter fun e => net.requester e = none) (Finset.univ : Finset B) net.source
  simp only [Finset.mem_univ, Finset.filter_true] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold pinPrivate
  congr 1
  ext e
  simp only [Finset.mem_filter]
  tauto

omit [Fintype E] in
theorem flow_telescope [Fintype E] (net : RedirectionIncidence E B) (lab : B → Bool)
    (v : Bool → ℝ) (U : Finset E) :
    (∑ b, ∑ e ∈ U with net.requester e = some b, v (lab b)) =
      ∑ b, ∑ e ∈ U with net.source e = b, outFlow net lab v e := by
  rw [sum_over_sources net U]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold outFlow
  cases h : net.requester e with
  | none => simp
  | some c => simp

/-- **Budget identity.** Here `r` is the size of the support and `2Q` the number of blocks in
reciprocal pairs. -/
theorem priceBudget_sum (net : RedirectionIncidence E B) (π : Price) (lab : B → Bool)
    (A : Finset E) :
    (∑ b, priceBudget net π lab A b) =
      π.d * Fintype.card B + π.w * Fintype.card E + (π.u - π.w) * A.card +
        π.vQ * ((reciprocalBlocks net).card / 2) + π.vB * (branchBlocks net).card -
        π.τ * ((A.filter fun e => net.requester e = none).card : ℝ) := by
  classical
  have h1 : (∑ b, (pinOut net A b : ℝ)) = A.card := by
    exact_mod_cast outgoing_card_sum net A
  have h2 : (∑ b, (pinIn net A b : ℝ)) = ∑ b, (pinShared net A b : ℝ) := by
    exact_mod_cast pinIn_sum_eq_shared net A
  have h3 : (∑ b, ((Aᶜ.filter fun e => net.source e = b).card : ℝ)) =
      (Fintype.card E : ℝ) - A.card := by
    have h := outgoing_card_sum net Aᶜ
    have hc := Finset.card_add_card_compl A
    have h' : (∑ b, ((Aᶜ.filter fun e => net.source e = b).card : ℝ)) = (Aᶜ.card : ℝ) := by
      exact_mod_cast h
    have hc' : (A.card : ℝ) + Aᶜ.card = Fintype.card E := by exact_mod_cast hc
    rw [h']; linarith
  have h4 : (∑ b, (pinPrivate net A b : ℝ)) =
      ((A.filter fun e => net.requester e = none).card : ℝ) := by
    exact_mod_cast pinPrivate_sum net A
  have h5 := flow_telescope net lab π.v Aᶜ
  have h6 : (∑ b, if b ∈ reciprocalBlocks net then π.vQ / 2 else 0) =
      π.vQ * ((reciprocalBlocks net).card / 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_univ_mem, nsmul_eq_mul]; ring
  have h7 : (∑ b, if b ∈ branchBlocks net then π.vB else 0) =
      π.vB * (branchBlocks net).card := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_univ_mem, nsmul_eq_mul]; ring
  simp only [priceBudget, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Capacity from a price.** The remaining hypothesis concerns one block, or one pair of
blocks exchanged by `σ`, at a time. -/
theorem capacity_of_price (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (θ : B → B → ℝ) (hθ : ∀ b b', b ≠ b' → θ b b' + θ b' b = 1) (A : Finset E)
    (H : Bool → ℝ → ℝ) (lab : B → Bool) (π : Price) (K : ℝ) (hK : 0 < K)
    (hline : π.d * Fintype.card B + π.w * Fintype.card E + (π.u - π.w) * A.card +
        π.vQ * ((reciprocalBlocks net).card / 2) + π.vB * (branchBlocks net).card -
        π.τ * ((A.filter fun e => net.requester e = none).card : ℝ) ≤ K)
    (σ : B → B) (hσ : ∀ b, σ (σ b) = b)
    (hslack : ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → ∀ b,
      0 ≤ blockSlack net (fun b => topoFactor (blockMu o net b) h) θ (fun b => H (lab b))
            (priceBudget net π lab A) A y b +
        blockSlack net (fun b => topoFactor (blockMu o net b) h) θ (fun b => H (lab b))
            (priceBudget net π lab A) A y (σ b)) :
    Capacity (topologyArray net (blockMu o net) h) A K := by
  refine topology_capacity net _ (blockMu_ge net) (fun b => ?_) h h0 h1 θ hθ A _ _ K hK
    ((priceBudget_sum net π lab A).le.trans hline) σ hσ hslack
  unfold blockMu topologyCoeff
  split_ifs <;> norm_num

end PoissonReserve.Paper1
