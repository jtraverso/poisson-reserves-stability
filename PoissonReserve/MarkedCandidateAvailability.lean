module

public import PoissonReserve.MarkedCandidateGeometry
public import PoissonReserve.CanonicalInjectionMoments


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem injection_range_iff_not_omitted (u : InjectionState) (r : Fin 3) :
    (∃ c : Fin 2, injectionRow u c = r) ↔ omittedRow u ≠ r := by
  revert u r
  decide +kernel

variable {E B R : Type*} [Fintype B] [DecidableEq R]

theorem markedOpposite_available_iff (net : CompletePhysicalIncidence E B R)
    (u : B → InjectionState) (p : B × Bool) :
    markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) = true ↔
      physicalOmittedAt net.toPhysicalIncidence u (canonicalEdge net u p.1 p.2) = false := by
  let e := canonicalEdge net u p.1 p.2
  have hp := canonicalEdge_spec net u p.1 p.2
  change _ ↔ physicalOmittedAt net.toPhysicalIncidence u e = false
  cases hreq : net.requester e with
  | none =>
      have ha := markedRowAvailable_opposite_private net u p hreq
      simp only [ha, Bool.false_eq_true, physicalOmittedAt, hreq, Bool.true_eq_false]
  | some b =>
      have hb : p.1 ≠ b := by
        intro he
        apply net.noLoop e
        exact hreq.trans (congrArg some (he.symm.trans hp.1.symm))
      constructor
      · intro ha
        obtain ⟨q,hq⟩ := of_decide_eq_true ha
        let f := canonicalEdge net u q.1 q.2
        have hqspec := canonicalEdge_spec net u q.1 q.2
        have hr : net.row f = net.row e := congrArg Prod.fst hq
        have hn := oppositeRequest_blocks_ne net u p q hq
        have hrequest := net.otherRequester e f hr.symm (by simpa only [e,f,hp.1,hqspec.1] using Ne.symm hn)
        have hqb : q.1 = b := by
          apply Option.some.inj
          exact (congrArg some hqspec.1.symm).trans (hrequest.symm.trans hreq)
        have hslot := (net.rowSlot b e f (Or.inr hreq) (Or.inl (hqspec.1.trans hqb))).mpr hr.symm
        have hne := omitted_not_in_image (u b) (boolColumn q.2)
        simp only [physicalOmittedAt, hreq]
        apply decide_eq_false
        rw [hslot]
        have hfrow : net.slot b f = injectionRow (u b) (boolColumn q.2) := by
          simpa only [f,hqb] using hqspec.2.1
        exact fun hh => hne (hfrow.symm.trans hh.symm)
      · intro ho
        have hne : omittedRow (u b) ≠ net.slot b e := by
          simpa only [physicalOmittedAt, hreq, decide_eq_false_iff_not] using ho
        obtain ⟨c,hc⟩ := (injection_range_iff_not_omitted (u b) (net.slot b e)).mpr hne
        let q : B × Bool := (b, columnBool c)
        let f := canonicalEdge net u q.1 q.2
        have hf := canonicalEdge_spec net u b (columnBool c)
        have hr : net.row f = net.row e := by
          apply (net.rowSlot b f e (Or.inl hf.1) (Or.inr hreq)).mp
          have hfrow : net.slot b f = injectionRow (u b) c := by
            simpa only [boolColumn_columnBool] using hf.2.1
          exact hfrow.trans hc
        have hl : net.label f = !net.label e := by
          have hnl : net.label f ≠ net.label e := net.labelDistinctSource f e hr (by
            simpa only [f,q,hf.1,e,hp.1] using Ne.symm hb)
          cases hlf : net.label f <;> cases hle : net.label e <;> simp_all
        apply decide_eq_true
        exact ⟨q, Prod.ext hr hl⟩

theorem markedOpposite_available (net : CompletePhysicalIncidence E B R)
    (u : B → InjectionState) (p : B × Bool) :
    markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) =
      !(physicalOmittedAt net.toPhysicalIncidence u (canonicalEdge net u p.1 p.2)) := by
  have hh := markedOpposite_available_iff net u p
  cases ha : markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) <;>
    cases ho : physicalOmittedAt net.toPhysicalIncidence u (canonicalEdge net u p.1 p.2) <;> simp_all

end PoissonReserve.R019
