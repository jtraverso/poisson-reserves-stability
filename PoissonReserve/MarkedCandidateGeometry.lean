module

public import PoissonReserve.MarkedRescueSampler


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem boolColumn_columnBool_geometry (c : Fin 2) : boolColumn (columnBool c) = c := by
  fin_cases c <;> rfl

theorem bool_finset_excluding (S : Finset Bool) (t : Bool) (ht : t ∉ S) :
    S = if (!t) ∈ S then {!t} else ∅ := by
  ext u
  by_cases ho : (!t) ∈ S
  · rw [ite_eq_left ho]
    cases t <;> cases u <;> simp_all
  · rw [ite_eq_right ho]
    cases t <;> cases u <;> simp_all

variable {E B R : Type*}

theorem canonicalEdge_unique (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (b : B) (t : Bool) (e : E) (hs : net.source e = b) (hc : net.column e = boolColumn t)
    (hr : net.slot b e = injectionRow (u b) (boolColumn t)) : canonicalEdge net u b t = e := by
  have hp := canonicalEdge_spec net u b t
  apply net.edge_ext _ _ (hp.1.trans hs.symm) (hp.2.2.trans hc.symm)
  exact (net.rowSlot b _ _ (Or.inl hp.1) (Or.inl hs)).mp (hp.2.1.trans hr.symm)

theorem canonicalEdge_eq_iff (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (e : E) :
    canonicalEdge net u (net.source e) (columnBool (net.column e)) = e ↔
      injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e := by
  constructor
  · intro he
    have hs := (canonicalEdge_spec net u (net.source e) (columnBool (net.column e))).2.1
    simpa only [he, boolColumn_columnBool_geometry] using hs.symm
  · intro he
    apply canonicalEdge_unique net u _ _ e rfl (boolColumn_columnBool_geometry _).symm
    simpa only [boolColumn_columnBool_geometry] using he.symm

theorem canonical_rows_distinct (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (p : B × Bool) :
    net.row (canonicalEdge net u p.1 p.2) ≠ net.row (canonicalEdge net u p.1 (!p.2)) := by
  rcases p with ⟨b,t⟩
  intro hr
  have hh := canonicalEdge_row_injective net u b hr
  cases t <;> cases hh

theorem oppositeRequest_blocks_ne (net : CompletePhysicalIncidence E B R)
    (u : B → InjectionState) (p q : B × Bool)
    (hq : canonicalRequestKey net u q = ((canonicalRequestKey net u p).1, !(canonicalRequestKey net u p).2)) :
    q.1 ≠ p.1 := by
  intro hb
  have hr := congrArg Prod.fst hq
  have ht : q.2 = p.2 := canonicalEdge_row_injective net u p.1 (by
    simpa only [canonicalRequestKey, hb] using hr)
  have hpq : q = p := Prod.ext hb ht
  subst q
  have hl := congrArg Prod.snd hq
  cases h : (canonicalRequestKey net u p).2 <;> simp [h] at hl

theorem oppositeRequest_shared (net : CompletePhysicalIncidence E B R)
    (u : B → InjectionState) (p q : B × Bool)
    (hq : canonicalRequestKey net u q = ((canonicalRequestKey net u p).1, !(canonicalRequestKey net u p).2)) :
    net.rowShared (canonicalRequestKey net u p).1 = true := by
  have hp := canonicalEdge_spec net u p.1 p.2
  have hqspec := canonicalEdge_spec net u q.1 q.2
  have hr := congrArg Prod.fst hq
  have hn := oppositeRequest_blocks_ne net u p q hq
  have hrequest := net.otherRequester (canonicalEdge net u p.1 p.2) (canonicalEdge net u q.1 q.2)
    hr.symm (by simpa only [hp.1, hqspec.1] using Ne.symm hn)
  have hshared := net.requesterShared (canonicalEdge net u p.1 p.2)
  simpa only [canonicalRequestKey, hrequest, Option.isSome_some] using hshared.symm

variable [Fintype B] [DecidableEq R]

theorem markedRowAvailable_opposite_private (net : CompletePhysicalIncidence E B R)
    (u : B → InjectionState) (p : B × Bool)
    (hprivate : net.requester (canonicalEdge net u p.1 p.2) = none) :
    markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) = false := by
  apply decide_eq_false
  rintro ⟨q, hq⟩
  have hs := oppositeRequest_shared net u p q hq
  have hr := net.requesterShared (canonicalEdge net u p.1 p.2)
  simp only [hprivate, Option.isSome_none] at hr
  have he : (false : Bool) = true := hr.trans hs
  cases he

omit [Fintype B] [DecidableEq R] in
theorem markedOccupied_empty_of_closed (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (b : B) (hg : θ.2.1 b = false) : markedOccupied net θ b = ∅ := by
  simp [markedOccupied, hg]

omit [Fintype B] [DecidableEq R] in
theorem markedOccupied_excludes_opposite_category (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (p : B × Bool)
    (hc : θ.2.2 (canonicalRequestKey net θ.1 p).1 ≠ (canonicalRequestKey net θ.1 p).2) :
    p.2 ∉ markedOccupied net θ p.1 := by
  simp only [markedOccupied, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  intro _
  exact hc

omit [Fintype B] [DecidableEq R] in
theorem markedOccupied_excludes_own_closed (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (p : B × Bool) (hg : θ.2.1 p.1 = false) :
    p.2 ∉ markedOccupied net θ p.1 := by simp [markedOccupied, hg]

omit [Fintype B] [DecidableEq R] in
theorem markedOccupied_other_formula (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (p : B × Bool) (hp : p.2 ∉ markedOccupied net θ p.1) :
    markedOccupied net θ p.1 = if θ.2.1 p.1 &&
      decide (θ.2.2 (net.row (canonicalEdge net θ.1 p.1 (!p.2))) = net.label (canonicalEdge net θ.1 p.1 (!p.2)))
      then {!p.2} else ∅ := by
  rw [bool_finset_excluding _ _ hp]
  simp [markedOccupied]

end PoissonReserve.R019
