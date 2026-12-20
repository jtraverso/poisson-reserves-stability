module

public import PoissonReserve.ConditionalCurvature
public import PoissonReserve.ConditionalPatterns
public import PoissonReserve.ConditionalRatios
public import Mathlib.Data.Fintype.Card

/-! Incidence constraints for every pin on an arbitrary compatible support. -/

@[expose] public section


namespace PoissonReserve.R018
variable {E B : Type*} [Fintype E] [DecidableEq E] [DecidableEq B]

def outgoingEdges (src : E → B) (S : Finset E) (b : B) : Finset E :=
  S.filter (fun e => src e = b)

def incomingEdges (dst : E → Option B) (S : Finset E) (b : B) : Finset E :=
  S.filter (fun e => dst e = some b)

def unpinnedEdges (A : Finset E) : Finset E := Finset.univ \ A

omit [Fintype E] [DecidableEq E] in
theorem outgoing_incoming_disjoint (src : E → B) (dst : E → Option B)
    (hloop : ∀ e, dst e ≠ some (src e)) (S : Finset E) (b : B) :
    Disjoint (outgoingEdges src S b) (incomingEdges dst S b) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have hs := (Finset.mem_filter.mp he).2
  have ht := (Finset.mem_filter.mp hf).2
  exact hloop e (by simpa [hs] using ht)

omit [Fintype E] in
theorem outgoing_incoming_card (src : E → B) (dst : E → Option B)
    (hloop : ∀ e, dst e ≠ some (src e)) (S : Finset E) (b : B) :
    (outgoingEdges src S b).card + (incomingEdges dst S b).card =
      (S.filter (fun e => src e = b ∨ dst e = some b)).card := by
  rw [← Finset.card_union_of_disjoint (outgoing_incoming_disjoint src dst hloop S b)]
  congr 1
  ext e
  simp only [outgoingEdges, incomingEdges, Finset.mem_union, Finset.mem_filter]
  tauto

omit [DecidableEq E] in
theorem source_column_capacity (src : E → B) (column : E → Fin 2)
    (hcol : ∀ e f, src e = src f → column e = column f → e = f) (b : B) :
    (outgoingEdges src Finset.univ b).card ≤ 2 := by
  have hb : (outgoingEdges src Finset.univ b).card ≤
      (Finset.univ : Finset (Fin 2)).card := by
    apply Finset.card_le_card_of_injOn column
    · intro e _
      exact Finset.mem_univ _
    · intro e he f hf hef
      apply hcol e f _ hef
      exact (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
  simpa using hb

omit [DecidableEq E] in
theorem block_row_capacity (src : E → B) (dst : E → Option B)
    (slot : B → E → Fin 3)
    (hrow : ∀ b e f, (src e = b ∨ dst e = some b) →
      (src f = b ∨ dst f = some b) → slot b e = slot b f → e = f) (b : B) :
    (Finset.univ.filter (fun e => src e = b ∨ dst e = some b)).card ≤ 3 := by
  have hb : (Finset.univ.filter (fun e => src e = b ∨ dst e = some b)).card ≤
      (Finset.univ : Finset (Fin 3)).card := by
    apply Finset.card_le_card_of_injOn (slot b)
    · intro e _
      exact Finset.mem_univ _
    · intro e he f hf hef
      exact hrow b e f (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hef
  simpa using hb

theorem filter_pin_partition (A : Finset E) (p : E → Prop) [DecidablePred p] :
    (A.filter p).card + ((unpinnedEdges A).filter p).card =
      (Finset.univ.filter p).card := by
  have hd : Disjoint (A.filter p) ((unpinnedEdges A).filter p) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    have ha := (Finset.mem_filter.mp he).1
    have hn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).2
    exact hn ha
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext e
  simp only [unpinnedEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  tauto

theorem outgoing_pin_partition (src : E → B) (A : Finset E) (b : B) :
    (outgoingEdges src A b).card + (outgoingEdges src (unpinnedEdges A) b).card =
      (outgoingEdges src Finset.univ b).card :=
  filter_pin_partition A (fun e => src e = b)

theorem incoming_pin_partition (dst : E → Option B) (A : Finset E) (b : B) :
    (incomingEdges dst A b).card + (incomingEdges dst (unpinnedEdges A) b).card =
      (incomingEdges dst Finset.univ b).card :=
  filter_pin_partition A (fun e => dst e = some b)

theorem source_local_counts (src : E → B) (dst : E → Option B)
    (A : Finset E) (e : E) (he : e ∉ A)
    (hout : (outgoingEdges src Finset.univ (src e)).card ≤ 2)
    (hall : (outgoingEdges src Finset.univ (src e)).card +
      (incomingEdges dst Finset.univ (src e)).card ≤ 3) :
    (outgoingEdges src A (src e)).card + 1 +
        ((outgoingEdges src (unpinnedEdges A) (src e)).erase e).card ≤ 2 ∧
    (outgoingEdges src A (src e)).card + (incomingEdges dst A (src e)).card + 1 +
        ((outgoingEdges src (unpinnedEdges A) (src e)).erase e).card +
        (incomingEdges dst (unpinnedEdges A) (src e)).card ≤ 3 := by
  have hem : e ∈ outgoingEdges src (unpinnedEdges A) (src e) := by
    simp [outgoingEdges, unpinnedEdges, he]
  have hc := Finset.card_erase_add_one hem
  have hp := outgoing_pin_partition src A (src e)
  have hi := incoming_pin_partition dst A (src e)
  omega

theorem requester_local_counts (src : E → B) (dst : E → Option B)
    (A : Finset E) (e : E) (b : B) (he : e ∉ A) (ht : dst e = some b)
    (hout : (outgoingEdges src Finset.univ b).card ≤ 2)
    (hall : (outgoingEdges src Finset.univ b).card +
      (incomingEdges dst Finset.univ b).card ≤ 3) :
    (outgoingEdges src A b).card + (outgoingEdges src (unpinnedEdges A) b).card ≤ 2 ∧
    (outgoingEdges src A b).card + (incomingEdges dst A b).card + 1 +
        (outgoingEdges src (unpinnedEdges A) b).card +
        ((incomingEdges dst (unpinnedEdges A) b).erase e).card ≤ 3 := by
  have hem : e ∈ incomingEdges dst (unpinnedEdges A) b := by
    simp [incomingEdges, unpinnedEdges, he, ht]
  have hc := Finset.card_erase_add_one hem
  have hp := outgoing_pin_partition src A b
  have hi := incoming_pin_partition dst A b
  omega

theorem reverse_overlap_counts (src : E → B) (dst : E → Option B)
    (A : Finset E) (a b : B) :
    ((incomingEdges dst (unpinnedEdges A) a) ∩
      (outgoingEdges src (unpinnedEdges A) b)).card ≤
    min (incomingEdges dst (unpinnedEdges A) a).card
      (outgoingEdges src (unpinnedEdges A) b).card := by
  exact le_min (Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right)

def blockPinType (src : E → B) (dst : E → Option B) (A : Finset E) (b : B) :
    PinType := pinTypeOf (outgoingEdges src A b).card (incomingEdges dst A b).card

theorem shared_incidence_pattern (src : E → B) (dst : E → Option B)
    (hloop : ∀ e, dst e ≠ some (src e))
    (column : E → Fin 2) (slot : B → E → Fin 3)
    (hcol : ∀ e f, src e = src f → column e = column f → e = f)
    (hrow : ∀ b e f, (src e = b ∨ dst e = some b) →
      (src f = b ∨ dst f = some b) → slot b e = slot b f → e = f)
    (A : Finset E) (e : E) (b : B) (he : e ∉ A) (ht : dst e = some b) :
    let U := unpinnedEdges A
    IncidenceAdmissible (blockPinType src dst A (src e)) (blockPinType src dst A b)
      ((outgoingEdges src U (src e)).erase e).card
      (incomingEdges dst U (src e)).card
      (outgoingEdges src U b).card ((incomingEdges dst U b).erase e).card
      ((incomingEdges dst U (src e)) ∩ (outgoingEdges src U b)).card := by
  dsimp only
  have hc (a : B) : (outgoingEdges src Finset.univ a).card +
      (incomingEdges dst Finset.univ a).card ≤ 3 := by
    rw [outgoing_incoming_card src dst hloop]
    exact block_row_capacity src dst slot hrow a
  have hs := source_local_counts src dst A e he
    (source_column_capacity src column hcol (src e)) (hc (src e))
  have ht' := requester_local_counts src dst A e b he ht
    (source_column_capacity src column hcol b) (hc b)
  have hi := pinTypeOf_counts (outgoingEdges src A (src e)).card
    (incomingEdges dst A (src e)).card (by omega)
  have hj := pinTypeOf_counts (outgoingEdges src A b).card
    (incomingEdges dst A b).card (by omega)
  have hq := reverse_overlap_counts src dst A (src e) b
  simp only [IncidenceAdmissible, blockPinType, hi.1, hi.2, hj.1, hj.2]
  exact ⟨hs.1, hs.2, ht'.1, ht'.2, le_trans hq (min_le_left _ _),
    le_trans hq (min_le_right _ _)⟩

theorem source_only_incidence_pattern (src : E → B) (dst : E → Option B)
    (A : Finset E) (e : E) (he : e ∉ A)
    (hout : (outgoingEdges src Finset.univ (src e)).card ≤ 2)
    (hall : (outgoingEdges src Finset.univ (src e)).card +
      (incomingEdges dst Finset.univ (src e)).card ≤ 3) :
    let U := unpinnedEdges A
    IncidenceAdmissible (blockPinType src dst A (src e)) 5
      ((outgoingEdges src U (src e)).erase e).card
      (incomingEdges dst U (src e)).card 0 0 0 := by
  dsimp only
  have hs := source_local_counts src dst A e he hout hall
  have hi := pinTypeOf_counts (outgoingEdges src A (src e)).card
    (incomingEdges dst A (src e)).card (by omega)
  simp only [IncidenceAdmissible, blockPinType, hi.1, hi.2]
  norm_num [pinnedOutgoing, pinnedIncoming]
  exact hs

theorem shared_incidence_budget (src : E → B) (dst : E → Option B)
    (hloop : ∀ e, dst e ≠ some (src e))
    (column : E → Fin 2) (slot : B → E → Fin 3)
    (hcol : ∀ e f, src e = src f → column e = column f → e = f)
    (hrow : ∀ b e f, (src e = b ∨ dst e = some b) →
      (src f = b ∨ dst f = some b) → slot b e = slot b f → e = f)
    (A : Finset E) (e : E) (b : B) (he : e ∉ A) (ht : dst e = some b)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    let U := unpinnedEdges A
    conditionalIncidenceBudget (blockPinType src dst A (src e)) (blockPinType src dst A b)
      ((outgoingEdges src U (src e)).erase e).card
      (incomingEdges dst U (src e)).card
      (outgoingEdges src U b).card ((incomingEdges dst U b).erase e).card
      ((incomingEdges dst U (src e)) ∩ (outgoingEdges src U b)).card h ≤ 241/252 := by
  dsimp only
  apply conditional_incidence_budget _ _ _ _ _ _ _ h h0 h1
  exact shared_incidence_pattern src dst hloop column slot hcol hrow A e b he ht

theorem source_only_incidence_budget (src : E → B) (dst : E → Option B)
    (A : Finset E) (e : E) (he : e ∉ A)
    (hout : (outgoingEdges src Finset.univ (src e)).card ≤ 2)
    (hall : (outgoingEdges src Finset.univ (src e)).card +
      (incomingEdges dst Finset.univ (src e)).card ≤ 3)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    let U := unpinnedEdges A
    conditionalIncidenceBudget (blockPinType src dst A (src e)) 5
      ((outgoingEdges src U (src e)).erase e).card
      (incomingEdges dst U (src e)).card 0 0 0 h ≤ 241/252 := by
  dsimp only
  apply conditional_incidence_budget _ _ _ _ _ _ _ h h0 h1
  exact source_only_incidence_pattern src dst A e he hout hall

omit [DecidableEq E] [DecidableEq B] in
theorem compatible_support_rank [Fintype B] (src : E → B) (column : E → Fin 2)
    (hcol : ∀ e f, src e = src f → column e = column f → e = f) :
    Fintype.card E ≤ 2 * Fintype.card B := by
  have hi : Function.Injective (fun e => (src e, column e)) := by
    intro e f hef
    exact hcol e f (congrArg Prod.fst hef) (congrArg Prod.snd hef)
  have hc := Fintype.card_le_of_injective (fun e => (src e, column e)) hi
  simpa [Fintype.card_prod, Nat.mul_comm] using hc

theorem unpinned_card (A : Finset E) :
    (unpinnedEdges A).card = Fintype.card E - A.card := by
  simp [unpinnedEdges, Finset.card_sdiff]

end PoissonReserve.R018
