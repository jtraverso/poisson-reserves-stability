module

public import PoissonReserve.Paper1.SourcePair

/-!
# P3: counting the safe set (R034 §2, R035 §2)

With `r` selected edges, `s` blocks and `Δ = 2s - r`:

* at most `Δ` edges are the only output of their block (`soleOut_card`);
* at most `2Δ` edges are unsafe (`unsafe_card`): a receiver with `i ≥ 2` inputs and `o` outputs
  has `i ≤ 2(2 - o)`;
* an unpinned safe edge without an unpinned safe partner in its block is a sole output, or its
  partner is pinned or unsafe, so there are at most `Δ + a + 2Δ` of them (`unpaired_card`);
* at most `(a - p) + 2Δ` shared edges are pinned or unsafe (`shared_le_safe`).
-/

@[expose] public section


set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
variable (net : RedirectionIncidence E B)

/-- Private edges: no requester. -/
def privEdges : Finset E := Finset.univ.filter fun e => net.requester e = none

/-- Edges that are the only output of their block. -/
def soleOut : Finset E :=
  Finset.univ.filter fun e => (outgoingEdges net.source Finset.univ (net.source e)).card = 1

open Classical in
/-- Edges that are not safe. -/
def unsafeEdges : Finset E := Finset.univ.filter fun e => ¬ Safe net e

theorem priv_safe {e : E} (he : e ∈ privEdges net) : Safe net e := by
  intro f h
  exact absurd (Finset.mem_filter.1 he).2 h

theorem priv_add_shared : (privEdges net).card + (sharedEdges net).card = Fintype.card E := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
    (fun e => net.requester e = none)
  simpa [privEdges, sharedEdges] using h

/-- `|soleOut| ≤ Δ`. -/
theorem soleOut_card : (soleOut net).card + Fintype.card E ≤ 2 * Fintype.card B := by
  have h1 := outgoing_card_sum net (soleOut net)
  have h2 := outgoing_card_sum net Finset.univ
  have h3 : ∀ b : B, (outgoingEdges net.source (soleOut net) b).card +
      (outgoingEdges net.source Finset.univ b).card ≤ 2 := by
    intro b
    have hsub : outgoingEdges net.source (soleOut net) b ⊆
        outgoingEdges net.source Finset.univ b :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    by_cases hb : (outgoingEdges net.source Finset.univ b).card = 1
    · have := Finset.card_le_card hsub
      omega
    · have h0 : outgoingEdges net.source (soleOut net) b = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        have h1 := Finset.mem_filter.1 he
        have hc : (outgoingEdges net.source Finset.univ (net.source e)).card = 1 :=
          (Finset.mem_filter.1 h1.1).2
        rw [h1.2] at hc
        exact hb hc
      rw [h0, Finset.card_empty]
      have := block_out_le net b
      omega
  have h4 := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset B)) => h3 b
  rw [Finset.sum_add_distrib, h1, h2] at h4
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
  omega

theorem unsafe_shared {e : E} (he : e ∈ unsafeEdges net) :
    ∃ b f, net.requester e = some b ∧ net.requester f = some b ∧ f ≠ e := by
  classical
  have h := (Finset.mem_filter.1 he).2
  simp only [Safe, not_forall] at h
  obtain ⟨f, hn, hf, hfe⟩ := h
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hn
  exact ⟨b, f, hb, hf.trans hb, hfe⟩

/-- `|unsafe| ≤ 2Δ`. -/
theorem unsafe_card : (unsafeEdges net).card + 2 * Fintype.card E ≤ 4 * Fintype.card B := by
  have h1 := incoming_private_card_sum net (unsafeEdges net)
  have h0 : ((unsafeEdges net).filter fun e => net.requester e = none).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨b, -, hb, -, -⟩ := unsafe_shared net (Finset.mem_filter.1 he).1
    rw [(Finset.mem_filter.1 he).2] at hb
    simp at hb
  have h2 := outgoing_card_sum net Finset.univ
  have h3 : ∀ b : B, (incomingEdges net.requester (unsafeEdges net) b).card +
      2 * (outgoingEdges net.source Finset.univ b).card ≤ 4 := by
    intro b
    have hio := block_incidence_le net b
    have ho := block_out_le net b
    have hsub : incomingEdges net.requester (unsafeEdges net) b ⊆
        incomingEdges net.requester Finset.univ b :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hc := Finset.card_le_card hsub
    rcases (incomingEdges net.requester (unsafeEdges net) b).eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty]; omega
    · obtain ⟨e, he⟩ := h
      simp only [incomingEdges, Finset.mem_filter] at he
      obtain ⟨b', f, hb', hf, hfe⟩ := unsafe_shared net he.1
      rw [he.2] at hb'
      cases hb'
      have h2 : 2 ≤ (incomingEdges net.requester Finset.univ b).card := by
        have : ({e, f} : Finset E) ⊆ incomingEdges net.requester Finset.univ b := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [incomingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl
          · exact he.2
          · exact hf
        have := Finset.card_le_card this
        rwa [Finset.card_pair (Ne.symm hfe)] at this
      omega
  have h4 := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset B)) => h3 b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2] at h4
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
  omega

open Classical in
/-- The other output of `f`'s block, if any. -/
def otherOut (f : E) : E :=
  if h : ∃ g, g ≠ f ∧ net.source g = net.source f then h.choose else f

theorem otherOut_spec {f : E} (h : ∃ g, g ≠ f ∧ net.source g = net.source f) :
    otherOut net f ≠ f ∧ net.source (otherOut net f) = net.source f := by
  classical
  unfold otherOut
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- Unpinned safe edges without a safe unpinned partner: at most `Δ + a + 2Δ`. -/
theorem unpaired_card (A : Finset E) :
    ((safeSet net A).filter fun f => ¬ (mates net (safeSet net A) f).Nonempty).card ≤
      (soleOut net).card + A.card + (unsafeEdges net).card := by
  classical
  set S := (safeSet net A).filter fun f => ¬ (mates net (safeSet net A) f).Nonempty
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun f => f ∈ soleOut net)
  have hin : (S.filter fun f => f ∈ soleOut net).card ≤ (soleOut net).card :=
    Finset.card_le_card fun f hf => (Finset.mem_filter.1 hf).2
  have hout : (S.filter fun f => f ∉ soleOut net).card ≤ (A ∪ unsafeEdges net).card := by
    have hex : ∀ f ∈ S.filter (fun f => f ∉ soleOut net),
        ∃ g, g ≠ f ∧ net.source g = net.source f := by
      intro f hf
      have hs : f ∉ soleOut net := (Finset.mem_filter.1 hf).2
      simp only [soleOut, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hpos : 0 < (outgoingEdges net.source Finset.univ (net.source f)).card :=
        Finset.card_pos.2 ⟨f, by simp [outgoingEdges]⟩
      have : 1 < (outgoingEdges net.source Finset.univ (net.source f)).card := by omega
      obtain ⟨g, hg, hgf⟩ := Finset.exists_mem_ne this f
      exact ⟨g, hgf, by simpa [outgoingEdges] using hg⟩
    refine Finset.card_le_card_of_injOn (otherOut net) ?_ ?_
    · intro f hf
      have hf' := hf
      have hS := (Finset.mem_filter.1 hf).1
      obtain ⟨hne, hsrc⟩ := otherOut_spec net (hex f hf)
      have hnm := (Finset.mem_filter.1 hS).2
      have hT := (Finset.mem_filter.1 hS).1
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      by_contra hc
      push Not at hc
      apply hnm
      refine ⟨otherOut net f, (mem_mates net).2 ⟨?_, hne, hsrc⟩⟩
      refine (mem_safeSet net).2 ⟨hc.1, ?_⟩
      by_contra hu
      exact hc.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
    · intro f1 hf1 f2 hf2 heq
      obtain ⟨h1, s1⟩ := otherOut_spec net (hex f1 hf1)
      obtain ⟨h2, s2⟩ := otherOut_spec net (hex f2 hf2)
      by_contra h12
      rw [heq] at h1 s1
      exact no_three net (otherOut net f2) f1 f2 h1 h2 h12 s1.symm s2.symm
  have hu := Finset.card_union_le A (unsafeEdges net)
  omega

/-- Pinned private edges. -/
theorem pinned_split (A : Finset E) :
    (A ∩ privEdges net).card + (A.filter fun e => net.requester e ≠ none).card = A.card := by
  have h := Finset.card_filter_add_card_filter_not (s := A) (fun e => net.requester e = none)
  have e1 : A ∩ privEdges net = A.filter fun e => net.requester e = none := by
    ext e; simp [privEdges]
  rw [e1]; exact h

/-- Remaining safe shared edges: `M ≤ |T ∩ shared| + (a - p) + 2Δ`. -/
theorem shared_le_safe (A : Finset E) :
    (sharedEdges net).card + (A ∩ privEdges net).card ≤
      ((safeSet net A).filter fun e => net.requester e ≠ none).card + A.card +
        (unsafeEdges net).card := by
  classical
  have hsub : sharedEdges net ⊆ ((safeSet net A).filter fun e => net.requester e ≠ none) ∪
      ((A.filter fun e => net.requester e ≠ none) ∪ unsafeEdges net) := by
    intro e he
    have hs : net.requester e ≠ none := (Finset.mem_filter.1 he).2
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hA : e ∈ A
    · exact Or.inr (Or.inl ⟨hA, hs⟩)
    · by_cases hsafe : Safe net e
      · exact Or.inl ⟨(mem_safeSet net).2 ⟨hA, hsafe⟩, hs⟩
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsafe⟩))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((safeSet net A).filter fun e => net.requester e ≠ none)
    ((A.filter fun e => net.requester e ≠ none) ∪ unsafeEdges net)
  have h3 := Finset.card_union_le (A.filter fun e => net.requester e ≠ none) (unsafeEdges net)
  have h4 := pinned_split net A
  omega

/-- Remaining private edges are all safe: `|T ∩ P| = P0 - p`. -/
theorem safe_priv_card (A : Finset E) :
    ((safeSet net A) ∩ privEdges net).card + (A ∩ privEdges net).card =
      (privEdges net).card := by
  have e1 : (safeSet net A) ∩ privEdges net = privEdges net \ A := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_sdiff, mem_safeSet]
    constructor
    · rintro ⟨⟨hA, -⟩, hp⟩; exact ⟨hp, hA⟩
    · rintro ⟨hp, hA⟩; exact ⟨⟨hA, priv_safe net hp⟩, hp⟩
  rw [e1, Finset.inter_comm]
  exact Finset.card_sdiff_add_card_inter _ _

end PoissonReserve.Paper1
