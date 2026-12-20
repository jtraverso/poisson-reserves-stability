module

public import PoissonReserve.MarkedRequirementGeometry
public import PoissonReserve.CoordinateProducts
public import PoissonReserve.RescueRequirementAverages
public import PoissonReserve.CanonicalInjectionMoments
public import PoissonReserve.RescueGateComparison


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
variable {E B R : Type*} [Fintype B] [DecidableEq R]

omit [Fintype B] [DecidableEq R] in
theorem canonical_key_other (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (e : E) (b : B) (hb : net.requester e = some b)
    (ho : omittedRow (u b) ≠ net.slot b e) :
    ∃ p : B × Bool, p.1 = b ∧ canonicalRequestKey net u p = (net.row e, !(net.label e)) := by
  let c := injectionColumn (u b) (net.slot b e)
  let t := columnBool c
  let f := canonicalEdge net u b t
  have hf := canonicalEdge_spec net u b t
  have ht : boolColumn t = c := boolColumn_columnBool c
  have hr : net.row f = net.row e := by
    apply (net.rowSlot b f e (Or.inl hf.1) (Or.inr hb)).mp
    rw [hf.2.1, ht]
    exact injectionColumn_row (u b) (net.slot b e) ho
  have hne : net.source f ≠ net.source e := by
    rw [hf.1]
    intro he
    exact net.noLoop e (hb.trans (congrArg some he))
  have hl := net.labelDistinctSource f e hr hne
  have heq : net.label f = !(net.label e) := by
    cases h1 : net.label f <;> cases h2 : net.label e <;> simp_all
  exact ⟨(b,t),rfl,Prod.ext hr heq⟩

theorem marked_other_available_iff (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (e : E) : markedRowAvailable net u (net.row e) (!(net.label e)) = true ↔
      ∃ b, net.requester e = some b ∧ omittedRow (u b) ≠ net.slot b e := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := of_decide_eq_true h
    let f := canonicalEdge net u p.1 p.2
    have hf := canonicalEdge_spec net u p.1 p.2
    have hr : net.row f = net.row e := congrArg Prod.fst hp
    have hl : net.label f = !(net.label e) := congrArg Prod.snd hp
    have hne : net.source e ≠ net.source f := by
      intro he
      have hh := net.labelSameSource e f hr.symm he
      rw [hl] at hh
      cases hq : net.label e <;>
        simp only [hq, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] at hh
    have hb : net.requester e = some p.1 := by
      exact (net.otherRequester e f hr.symm hne).trans
        (congrArg some (show net.source f = p.1 from hf.1))
    refine ⟨p.1,hb,?_⟩
    have hs := (net.rowSlot p.1 f e (Or.inl hf.1) (Or.inr hb)).mpr hr
    rw [hf.2.1] at hs
    rw [← hs]
    exact Ne.symm (omitted_not_in_image (u p.1) (boolColumn p.2))
  · rintro ⟨b,hb,ho⟩
    obtain ⟨p,_,hp⟩ := canonical_key_other net u e b hb ho
    apply decide_eq_true
    exact ⟨p,hp⟩

theorem marked_other_available_none (net : CompletePhysicalIncidence E B R) (u : B→InjectionState)
    (e : E) (he : net.requester e=none) :
    markedRowAvailable net u (net.row e) (!net.label e)=false := by
  cases ha : markedRowAvailable net u (net.row e) (!net.label e) with
  | false => rfl
  | true =>
      obtain ⟨b,hb,_⟩ := (marked_other_available_iff net u e).1 ha
      rw [he] at hb
      cases hb

theorem marked_other_available_omitted (net : CompletePhysicalIncidence E B R) (u : B→InjectionState)
    (e : E) (b : B) (he : net.requester e=some b) (ho : omittedRow (u b)=net.slot b e) :
    markedRowAvailable net u (net.row e) (!net.label e)=false := by
  cases ha : markedRowAvailable net u (net.row e) (!net.label e) with
  | false => rfl
  | true =>
      obtain ⟨b',hb',ho'⟩ := (marked_other_available_iff net u e).1 ha
      have hbb : b'=b := Option.some.inj (hb'.symm.trans he)
      subst b'
      exact (ho' ho).elim

theorem marked_other_available_present (net : CompletePhysicalIncidence E B R) (u : B→InjectionState)
    (e : E) (b : B) (he : net.requester e=some b) (ho : omittedRow (u b)≠net.slot b e) :
    markedRowAvailable net u (net.row e) (!net.label e)=true :=
  (marked_other_available_iff net u e).2 ⟨b,he,ho⟩

theorem marked_other_opened (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (e : E) (b : B) (he : net.requester e=some b) (ho : omittedRow (θ.1 b)≠net.slot b e) :
    markedRowOpened net θ (net.row e) (!net.label e)=θ.2.1 b := by
  obtain ⟨p,hp,hkey⟩ := canonical_key_other net θ.1 e b he ho
  have hh := markedRowOpened_at net θ p
  simpa only [hkey,hp] using hh

theorem marked_own_available (net : CompletePhysicalIncidence E B R) (u : B→InjectionState)
    (e : E) (he : physicalCanonical net u e) :
    markedRowAvailable net u (net.row e) (net.label e)=true := by
  have hh := markedRowAvailable_at net u (net.source e,columnBool (net.column e))
  simpa only [canonicalRequestKey,canonicalEdge_of_realized net u e he] using hh

theorem marked_own_opened (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (e : E) (he : physicalCanonical net θ.1 e) :
    markedRowOpened net θ (net.row e) (net.label e)=θ.2.1 (net.source e) := by
  have hh := markedRowOpened_at net θ (net.source e,columnBool (net.column e))
  simpa only [canonicalRequestKey,canonicalEdge_of_realized net θ.1 e he] using hh

variable [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B]

omit [Fintype E] [Fintype R] [DecidableEq B] in
/-- The exact one-row category average is the concrete rescue gate factor. -/
theorem physical_requirement_category_average (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (u : B→InjectionState) (g : B→Bool) (e : S) (he : physicalCanonical net u e.val)
    (q c r : ℝ) :
    (∑a : Bool,(1/2 : ℝ)*requirementMajorant
      (physicalRescueRequirement net (u,(g,fun _ => a)) e.val) q c r) =
      (1/2 : ℝ)*rescueGateFactor (restrictIncidence net.toPhysicalIncidence S hS) u q (1-q) c r e g := by
  let θ : MarkedAuxiliary B R := (u,(g,fun _ => false))
  have ha := marked_own_available net u e.val he
  have hp : net.rowShared (net.row e.val)=false →
      markedRowAvailable net u (net.row e.val) (!net.label e.val)=false := by
    intro hprivate
    cases hreq : net.requester e.val with
    | none => exact marked_other_available_none net u e.val hreq
    | some b =>
        have hshared := net.requesterShared e.val
        simp only [hreq,Option.isSome_some,hprivate] at hshared
        cases hshared
  change (∑a : Bool,(1/2 : ℝ)*requirementMajorant
    (rescueRequirement (net.rowShared (net.row e.val)) (markedRowAvailable net u (net.row e.val))
      (markedRowOpened net θ (net.row e.val)) a (net.label e.val)) q c r) = _
  rw [requirement_category_average _ _ _ _ q c r ha hp,marked_own_opened net θ e.val he]
  change (q+(1-q)*(if g (net.source e.val) then 1 else 0)+
    (if net.rowShared (net.row e.val) then
      (if markedRowAvailable net u (net.row e.val) (!net.label e.val) then
        c*(if markedRowOpened net θ (net.row e.val) (!net.label e.val) then 0 else 1) else q)
      else q*r))/2 =
    (1/2 : ℝ)*(q+(1-q)*(if g (net.source e.val) then 1 else 0)+
      match net.requester e.val with
      | none => q*r
      | some b => if omittedRow (u b)=net.slot b e.val then q else c*(1-(if g b then 1 else 0)))
  have hshared := net.requesterShared e.val
  cases hreq : net.requester e.val with
  | none =>
      have hrow : net.rowShared (net.row e.val)=false := by simpa only [hreq,Option.isSome_none] using hshared.symm
      simp only [hrow,Bool.false_eq_true,ite_false]
      ring
  | some b =>
      have hrow : net.rowShared (net.row e.val)=true := by simpa only [hreq,Option.isSome_some] using hshared.symm
      by_cases ho : omittedRow (u b)=net.slot b e.val
      · rw [hrow,marked_other_available_omitted net u e.val b hreq ho]
        simp only [ite_true,Bool.false_eq_true,ite_false,ho]
        ring
      · rw [hrow,marked_other_available_present net u e.val b hreq ho,marked_other_opened net θ e.val b hreq ho]
        simp only [ite_true,ite_eq_right ho]
        change (q+(1-q)*(if g (net.source e.val) then 1 else 0)+c*(if g b then 0 else 1))/2 = _
        cases g b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring

end PoissonReserve.R019
