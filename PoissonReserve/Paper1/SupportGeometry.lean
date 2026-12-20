module

public import PoissonReserve.RedirectionNetwork
public import PoissonReserve.NormalizedBlockFactors

/-!
# P3: density domain of a compatible support (R031, R032)

`r` selected edges, `M` shared ones, `B` blocks with two shared outputs, `T` the blocks lying in
reciprocal pairs (`|T| = 2Q`) and `Δ = 2s - r`. These are the bounds that delimit the atlas.
-/

@[expose] public section


open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- Shared outgoing edges of a block. -/
def sharedOut (net : RedirectionIncidence E B) (b : B) : Finset E :=
  Finset.univ.filter fun e => net.source e = b ∧ net.requester e ≠ none

/-- All shared edges of the support. -/
def sharedEdges (net : RedirectionIncidence E B) : Finset E :=
  Finset.univ.filter fun e => net.requester e ≠ none

/-- Blocks with two shared outputs. -/
def branchBlocks (net : RedirectionIncidence E B) : Finset B :=
  Finset.univ.filter fun b => (sharedOut net b).card = 2

/-- Full OOI blocks: two outputs and one input in the support. -/
def FullOOI (net : RedirectionIncidence E B) (b : B) : Prop :=
  (outgoingEdges net.source Finset.univ b).card = 2 ∧
    (incomingEdges net.requester Finset.univ b).card = 1

/-- `b` and `c` are full OOI blocks joined by selected edges in both directions. -/
def Reciprocal (net : RedirectionIncidence E B) (b c : B) : Prop :=
  FullOOI net b ∧ FullOOI net c ∧ (∃ e, net.source e = b ∧ net.requester e = some c) ∧
    ∃ e, net.source e = c ∧ net.requester e = some b

open Classical in
/-- Blocks lying in some reciprocal pair. -/
noncomputable def reciprocalBlocks (net : RedirectionIncidence E B) : Finset B :=
  Finset.univ.filter fun b => ∃ c, Reciprocal net b c

omit [Fintype B] in
theorem block_incidence_le (net : RedirectionIncidence E B) (b : B) :
    (outgoingEdges net.source Finset.univ b).card +
      (incomingEdges net.requester Finset.univ b).card ≤ 3 := by
  rw [outgoing_incoming_card net.source net.requester net.noLoop]
  have h : (((Finset.univ : Finset E).filter
      fun e => net.source e = b ∨ net.requester e = some b).image (net.slot b)).card =
      ((Finset.univ : Finset E).filter
        fun e => net.source e = b ∨ net.requester e = some b).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf hef
    exact net.rowInjective b e f (by simpa using he) (by simpa using hf) hef
  rw [← h]
  exact (Finset.card_le_univ _).trans (by simp)

omit [Fintype B] in
theorem block_out_le (net : RedirectionIncidence E B) (b : B) :
    (outgoingEdges net.source Finset.univ b).card ≤ 2 := by
  have h : ((outgoingEdges net.source Finset.univ b).image net.column).card =
      (outgoingEdges net.source Finset.univ b).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf hef
    have h1 := (Finset.mem_filter.1 he).2
    have h2 := (Finset.mem_filter.1 hf).2
    exact net.columnInjective e f (h1.trans h2.symm) hef
  rw [← h]
  exact (Finset.card_le_univ _).trans (by simp)

omit [Fintype B] in
theorem sharedOut_le (net : RedirectionIncidence E B) (b : B) : (sharedOut net b).card ≤ 2 :=
  (Finset.card_le_card fun e he => by
    simp only [sharedOut, Finset.mem_filter] at he
    exact Finset.mem_filter.2 ⟨he.1, he.2.1⟩).trans (block_out_le net b)

theorem sharedOut_sum (net : RedirectionIncidence E B) :
    (∑ b, (sharedOut net b).card) = (sharedEdges net).card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (sharedEdges net) (Finset.univ : Finset B)
    net.source
  simp only [Finset.mem_univ, Finset.filter_true] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ext e
  simp [sharedOut, sharedEdges, and_comm]

/-- `r + M ≤ 3s`. -/
theorem rank_add_shared_le (net : RedirectionIncidence E B) :
    Fintype.card E + (sharedEdges net).card ≤ 3 * Fintype.card B := by
  have h1 := outgoing_card_sum net Finset.univ
  have h2 := incoming_private_card_sum net Finset.univ
  have h3 : ((Finset.univ : Finset E).filter fun e => net.requester e = none).card +
      (sharedEdges net).card = (Finset.univ : Finset E).card :=
    Finset.card_filter_add_card_filter_not _
  have h4 : (∑ b, ((outgoingEdges net.source Finset.univ b).card +
      (incomingEdges net.requester Finset.univ b).card)) ≤ ∑ _b : B, 3 :=
    Finset.sum_le_sum fun b _ => block_incidence_le net b
  rw [Finset.sum_add_distrib, h1] at h4
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4 h2 h3
  omega

omit [Fintype B] in
theorem reciprocal_shared_pos [Fintype B] (net : RedirectionIncidence E B) (b : B)
    (h : b ∈ reciprocalBlocks net) : 1 ≤ (sharedOut net b).card := by
  classical
  obtain ⟨c, -, -, ⟨e, he, hr⟩, -⟩ := (Finset.mem_filter.1 h).2
  exact Finset.card_pos.2 ⟨e, by simp [sharedOut, he, hr]⟩

/-- `B + 2Q ≤ M`, with `2Q` the number of blocks in reciprocal pairs. -/
theorem branch_add_reciprocal_le (net : RedirectionIncidence E B) :
    (branchBlocks net).card + (reciprocalBlocks net).card ≤ (sharedEdges net).card := by
  rw [← sharedOut_sum, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ branchBlocks net)
      (fun b => (sharedOut net b).card)]
  classical
  have e1 : (∑ b ∈ Finset.univ.filter (fun b => b ∈ branchBlocks net), (sharedOut net b).card) =
      2 * (branchBlocks net).card := by
    have h : ∀ b ∈ Finset.univ.filter (fun b => b ∈ branchBlocks net),
        (sharedOut net b).card = 2 := fun b hb => by
      have h1 := (Finset.mem_filter.1 hb).2
      exact (Finset.mem_filter.1 h1).2
    rw [Finset.sum_congr rfl h]
    simp [Finset.filter_mem_eq_inter, mul_comm]
  have e2 : (reciprocalBlocks net \ branchBlocks net).card ≤
      ∑ b ∈ Finset.univ.filter (fun b => ¬ b ∈ branchBlocks net), (sharedOut net b).card := by
    rw [Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum fun b hb =>
      reciprocal_shared_pos net b (Finset.mem_sdiff.1 hb).1).trans ?_
    exact Finset.sum_le_sum_of_subset fun b hb => by
      simpa using (Finset.mem_sdiff.1 hb).2
  have e3 : (reciprocalBlocks net).card ≤
      (reciprocalBlocks net \ branchBlocks net).card + (branchBlocks net).card :=
    Finset.card_le_card_sdiff_add_card
  simp only [← Finset.card_eq_sum_ones]
  omega

/-- `2B ≤ M`. -/
theorem two_branch_le (net : RedirectionIncidence E B) :
    2 * (branchBlocks net).card ≤ (sharedEdges net).card := by
  rw [← sharedOut_sum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  calc (∑ _b ∈ branchBlocks net, 2) = ∑ b ∈ branchBlocks net, (sharedOut net b).card :=
        Finset.sum_congr rfl fun b hb => (Finset.mem_filter.1 hb).2.symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem shared_le_rank (net : RedirectionIncidence E B) :
    (sharedEdges net).card ≤ Fintype.card E := Finset.card_le_univ _

/-- The density domain of the atlas: `4B ≤ 3s`, `2Q ≤ s`, and the three rank bounds. -/
theorem support_domain (net : RedirectionIncidence E B) :
    4 * (branchBlocks net).card ≤ 3 * Fintype.card B ∧
    (reciprocalBlocks net).card ≤ Fintype.card B ∧
    Fintype.card E ≤ 2 * Fintype.card B ∧
    Fintype.card E + 2 * (branchBlocks net).card ≤ 3 * Fintype.card B ∧
    Fintype.card E + (branchBlocks net).card + (reciprocalBlocks net).card ≤
      3 * Fintype.card B := by
  have h1 := rank_add_shared_le net
  have h2 := branch_add_reciprocal_le net
  have h3 := two_branch_le net
  have h4 := shared_le_rank net
  refine ⟨by omega, Finset.card_le_univ _, ?_, by omega, by omega⟩
  exact compatible_support_rank net.source net.column net.columnInjective

/-- At least `2r - 3s` selected edges are private; the credit of R033 feeds on them. -/
theorem private_edges_ge (net : RedirectionIncidence E B) :
    2 * Fintype.card E ≤ 3 * Fintype.card B +
      ((Finset.univ : Finset E).filter fun e => net.requester e = none).card := by
  have h1 := rank_add_shared_le net
  have h3 : ((Finset.univ : Finset E).filter fun e => net.requester e = none).card +
      (sharedEdges net).card = (Finset.univ : Finset E).card :=
    Finset.card_filter_add_card_filter_not _
  simp only [Finset.card_univ] at h3
  omega

end PoissonReserve.Paper1
