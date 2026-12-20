module

public import PoissonReserve.MarkedRequirementIntegration
public import PoissonReserve.CanonicalInjectionMoments

/-! Concrete endpoints for the bank requirements of compatible rescue inclusions. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

def physicalRescueRequirement (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) : RescueRequirement :=
  rescueRequirement (net.rowShared (net.row e)) (markedRowAvailable net θ.1 (net.row e))
    (markedRowOpened net θ (net.row e)) (θ.2.2 (net.row e)) (net.label e)

def physicalRequirementKey (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) : B × Bool :=
  if h : physicalRescueRequirement net θ e = .trigger then
    Classical.choose (of_decide_eq_true (rescueRequirement_trigger
      (net.rowShared (net.row e)) (markedRowAvailable net θ.1 (net.row e))
      (markedRowOpened net θ (net.row e)) (θ.2.2 (net.row e)) (net.label e) h).2.2.1)
  else (net.source e, columnBool (net.column e))

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirementKey_trigger_spec (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) (ht : physicalRescueRequirement net θ e = .trigger) :
    canonicalRequestKey net θ.1 (physicalRequirementKey net θ e) =
      (net.row e, θ.2.2 (net.row e)) := by
  unfold physicalRequirementKey
  rw [dite_eq_left ht]
  exact Classical.choose_spec (of_decide_eq_true (rescueRequirement_trigger
    (net.rowShared (net.row e)) (markedRowAvailable net θ.1 (net.row e))
    (markedRowOpened net θ (net.row e)) (θ.2.2 (net.row e)) (net.label e) ht).2.2.1)

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirementKey_nontrigger (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) (ht : physicalRescueRequirement net θ e ≠ .trigger) :
    physicalRequirementKey net θ e = (net.source e, columnBool (net.column e)) := by
  rw [physicalRequirementKey, dite_eq_right ht]

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirementKey_row (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) (hu : physicalCanonical net θ.1 e) :
    net.row (canonicalEdge net θ.1 (physicalRequirementKey net θ e).1
      (physicalRequirementKey net θ e).2) = net.row e := by
  by_cases ht : physicalRescueRequirement net θ e = .trigger
  · exact congrArg Prod.fst (physicalRequirementKey_trigger_spec net θ e ht)
  · rw [physicalRequirementKey_nontrigger net θ e ht]
    rw [canonicalEdge_of_realized net θ.1 e hu]

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirementKey_trigger_empty (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) (ht : physicalRescueRequirement net θ e = .trigger) :
    markedOccupied net θ (physicalRequirementKey net θ e).1 = ∅ := by
  have hi := rescueRequirement_trigger (net.rowShared (net.row e))
    (markedRowAvailable net θ.1 (net.row e)) (markedRowOpened net θ (net.row e))
    (θ.2.2 (net.row e)) (net.label e) ht
  have ho := markedRowOpened_at net θ (physicalRequirementKey net θ e)
  rw [physicalRequirementKey_trigger_spec net θ e ht] at ho
  have hgate : θ.2.1 (physicalRequirementKey net θ e).1 = false :=
    ho.symm.trans hi.2.2.2.2
  simp [markedOccupied, hgate]

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirementKey_ordinary (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) (p : Bool)
    (ho : physicalRescueRequirement net θ e = .ordinary p) :
    physicalRequirementKey net θ e = (net.source e, columnBool (net.column e)) := by
  apply physicalRequirementKey_nontrigger
  rw [ho]
  exact RescueRequirement.noConfusion

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physical_ordinary_row_not_owned (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) (p : Bool)
    (ho : physicalRescueRequirement net θ e = .ordinary p)
    (j : B) (t : Bool) (ht : t ∈ markedOccupied net θ j) :
    net.row (canonicalEdge net θ.1 j t) ≠ net.row e := by
  have hi := rescueRequirement_ordinary (net.rowShared (net.row e))
    (markedRowAvailable net θ.1 (net.row e)) (markedRowOpened net θ (net.row e))
    (θ.2.2 (net.row e)) (net.label e) p ho
  have hp := (markedInitial_at net θ (j,t)).2 ht
  intro hr
  simp only [canonicalRequestKey, hr] at hp
  rw [hi.2] at hp
  cases hp

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirementKey_ordinary_not_occupied (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) (p : Bool)
    (ho : physicalRescueRequirement net θ e = .ordinary p)
    (hu : physicalCanonical net θ.1 e) :
    (physicalRequirementKey net θ e).2 ∉ markedOccupied net θ (physicalRequirementKey net θ e).1 := by
  intro ht
  exact physical_ordinary_row_not_owned net θ e p ho _ _ ht
    (physicalRequirementKey_row net θ e hu)

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirementKey_injective_on (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    Set.InjOn (physicalRequirementKey net θ) S := by
  intro e he f hf hk
  by_contra hef
  have hr := physicalRequirementKey_row net θ e (hu e he)
  have hs := physicalRequirementKey_row net θ f (hu f hf)
  rw [hk] at hr
  exact (hS e he f hf hef).1 (hr.symm.trans hs)

def physicalRequirementEndpoints (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) : S × Bool ↪ V where
  toFun x := if x.2 then emb.columnVertex (physicalRequirementKey net θ x.1.val)
    else emb.rowVertex (net.row x.1.val)
  inj' := by
    rintro ⟨⟨e,he⟩,t⟩ ⟨⟨f,hf⟩,c⟩ h
    cases t <;> cases c
    · have hr : net.row e = net.row f := emb.rowVertex.injective h
      have hef : e=f := by
        by_contra hn
        exact (hS e he f hf hn).1 hr
      subst f
      rfl
    · exact False.elim (emb.disjoint _ _ _ h)
    · exact False.elim (emb.disjoint _ _ _ h.symm)
    · have hk : physicalRequirementKey net θ e = physicalRequirementKey net θ f :=
        emb.columnVertex.injective h
      have hef := physicalRequirementKey_injective_on net θ S hS hu he hf hk
      subst f
      rfl

def physicalTriggerSet (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (S : Finset E) : Finset S :=
  Finset.univ.filter (fun e => physicalRescueRequirement net θ e.val = .trigger)

def physicalOrdinarySet (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (S : Finset E) : Finset S :=
  Finset.univ.filter (fun e => ∃ p, physicalRescueRequirement net θ e.val = .ordinary p)

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirementKey_nontrigger_spec (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) (hu : physicalCanonical net θ.1 e)
    (ht : physicalRescueRequirement net θ e ≠ .trigger) :
    canonicalRequestKey net θ.1 (physicalRequirementKey net θ e) = (net.row e, net.label e) := by
  rw [physicalRequirementKey_nontrigger net θ e ht]
  simp only [canonicalRequestKey, canonicalEdge_of_realized net θ.1 e hu]

omit [Fintype E] [Fintype R] [Fintype V] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirement_ordinary_bank (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (σ : BankState V) (e : E) (p : Bool) (hu : physicalCanonical net θ.1 e)
    (ho : physicalRescueRequirement net θ e = .ordinary p) :
    markedRowBank net emb θ σ (net.row e) (net.label e) =
      decide (bankPartner σ (emb.rowVertex (net.row e)) =
        emb.columnVertex (physicalRequirementKey net θ e)) := by
  have ht : physicalRescueRequirement net θ e ≠ .trigger := by rw [ho]; exact RescueRequirement.noConfusion
  have h := markedRowBank_at net emb θ σ (physicalRequirementKey net θ e)
  rw [physicalRequirementKey_nontrigger_spec net θ e hu ht] at h
  simpa only [canonicalBankHit, physicalRequirementKey_row net θ e hu] using h

omit [Fintype E] [Fintype R] [Fintype V] [DecidableEq E] [DecidableEq B] in
theorem physicalRequirement_trigger_bank (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (σ : BankState V) (e : E) (ht : physicalRescueRequirement net θ e = .trigger) :
    markedRowBank net emb θ σ (net.row e) (θ.2.2 (net.row e)) =
      decide (bankPartner σ (emb.rowVertex (net.row e)) =
        emb.columnVertex (physicalRequirementKey net θ e)) := by
  have hs := physicalRequirementKey_trigger_spec net θ e ht
  have hr : net.row (canonicalEdge net θ.1 (physicalRequirementKey net θ e).1
      (physicalRequirementKey net θ e).2) = net.row e := congrArg Prod.fst hs
  have h := markedRowBank_at net emb θ σ (physicalRequirementKey net θ e)
  rw [hs] at h
  simpa only [canonicalBankHit, hr] using h

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalTrigger_ordinary_disjoint (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (S : Finset E) :
    Disjoint (physicalTriggerSet net θ S) (physicalOrdinarySet net θ S) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have ht := (Finset.mem_filter.mp he).2
  obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hf).2
  rw [ht] at hp
  cases hp

end PoissonReserve.R019
