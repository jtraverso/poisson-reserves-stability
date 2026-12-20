module

public import PoissonReserve.ConcreteBlockSampler
public import PoissonReserve.RescueClocks


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq R] [DecidableEq V]

def canonicalRequestKey (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (p : B × Bool) : R × Bool :=
  (net.row (canonicalEdge net u p.1 p.2), net.label (canonicalEdge net u p.1 p.2))

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq R] in
theorem canonicalRequestKey_injective (net : CompletePhysicalIncidence E B R) (u : B → InjectionState) :
    Function.Injective (canonicalRequestKey net u) := by
  intro p q hpq
  have hr := congrArg Prod.fst hpq
  have hl := congrArg Prod.snd hpq
  have hp := canonicalEdge_spec net u p.1 p.2
  have hq := canonicalEdge_spec net u q.1 q.2
  have hb : p.1 = q.1 := by
    by_contra hne
    exact net.labelDistinctSource _ _ hr (by simpa [hp.1, hq.1] using hne) hl
  apply Prod.ext hb
  apply canonicalEdge_row_injective net u p.1
  simpa only [canonicalRequestKey, hb] using hr

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq R] in
theorem canonicalRequestKey_fibre (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (p : B × Bool) (P : B × Bool → Prop) :
    (∃ q, canonicalRequestKey net u q = canonicalRequestKey net u p ∧ P q) ↔ P p := by
  constructor
  · rintro ⟨q, hq, hP⟩
    simpa only [canonicalRequestKey_injective net u hq] using hP
  · intro hP
    exact ⟨p, rfl, hP⟩

def markedRowAvailable (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (r : R) (side : Bool) : Bool :=
  decide (∃ p : B × Bool, canonicalRequestKey net u p = (r, side))

def markedRowOpened (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (r : R) (side : Bool) : Bool :=
  decide (∃ p : B × Bool, canonicalRequestKey net θ.1 p = (r, side) ∧ θ.2.1 p.1 = true)

def canonicalBankHit (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (σ : BankState V) (p : B × Bool) : Prop :=
  bankPartner σ (emb.rowVertex (net.row (canonicalEdge net u p.1 p.2))) = emb.columnVertex p

instance (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (σ : BankState V) (p : B × Bool) :
    Decidable (canonicalBankHit net emb u σ p) :=
  inferInstanceAs (Decidable (
    bankPartner σ (emb.rowVertex (net.row (canonicalEdge net u p.1 p.2))) = emb.columnVertex p))

def markedRowBank (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (r : R) (side : Bool) : Bool :=
  decide (∃ p : B × Bool, canonicalRequestKey net θ.1 p = (r, side) ∧ canonicalBankHit net emb θ.1 σ p)

omit [Fintype E] [Fintype R] [DecidableEq E] in
theorem markedRowAvailable_at (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (p : B × Bool) : markedRowAvailable net u (canonicalRequestKey net u p).1
      (canonicalRequestKey net u p).2 = true := by
  apply decide_eq_true
  exact ⟨p, rfl⟩

omit [Fintype E] [Fintype R] [DecidableEq E] in
theorem markedRowOpened_at (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (p : B × Bool) : markedRowOpened net θ (canonicalRequestKey net θ.1 p).1
      (canonicalRequestKey net θ.1 p).2 = θ.2.1 p.1 := by
  change decide (∃ q, canonicalRequestKey net θ.1 q = canonicalRequestKey net θ.1 p ∧ θ.2.1 q.1 = true) = _
  simp only [canonicalRequestKey_fibre, Bool.decide_coe]

omit [Fintype E] [Fintype R] [Fintype V] [DecidableEq E] in
theorem markedRowBank_at (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (p : B × Bool) :
    markedRowBank net emb θ σ (canonicalRequestKey net θ.1 p).1
      (canonicalRequestKey net θ.1 p).2 = decide (canonicalBankHit net emb θ.1 σ p) := by
  change decide (∃ q, canonicalRequestKey net θ.1 q = canonicalRequestKey net θ.1 p ∧
    canonicalBankHit net emb θ.1 σ q) = _
  simp only [canonicalRequestKey_fibre]

omit [Fintype E] [Fintype R] [Fintype V] [DecidableEq E] in
theorem markedRowBank_compatible (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (r : R) :
    rowBankCompatible (markedRowAvailable net θ.1 r) (markedRowBank net emb θ σ r) := by
  rintro ⟨_, hb0, _, hb1⟩
  obtain ⟨p, hp, hbp⟩ := of_decide_eq_true hb0
  obtain ⟨q, hq, hbq⟩ := of_decide_eq_true hb1
  have hrp : net.row (canonicalEdge net θ.1 p.1 p.2) = r := congrArg Prod.fst hp
  have hrq : net.row (canonicalEdge net θ.1 q.1 q.2) = r := congrArg Prod.fst hq
  have hpq : p = q := emb.columnVertex.injective (by
    exact hbp.symm.trans ((congrArg (fun x => bankPartner σ (emb.rowVertex x))
      (hrp.trans hrq.symm)).trans hbq))
  subst q
  have hh : (false : Bool) = true := (congrArg Prod.snd hp).symm.trans (congrArg Prod.snd hq)
  cases hh

def markedRowPlan (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (r : R) : RescueRowPlan :=
  rescueRowPlan (net.rowShared r) (markedRowAvailable net θ.1 r) (markedRowOpened net θ r)
    (markedRowBank net emb θ σ r) (θ.2.2 r)

def markedRowLabels (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) (r : R) : Option Bool :=
  rescueRowOutput (markedRowPlan net emb θ σ r) (a r)

def markedRescueOutput (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) : Finset E :=
  (Finset.univ.filter (fun p : B × Bool =>
    markedRowLabels net emb θ σ a (canonicalRequestKey net θ.1 p).1 = some (canonicalRequestKey net θ.1 p).2)).image
      (fun p => canonicalEdge net θ.1 p.1 p.2)

omit [Fintype E] [Fintype R] [DecidableEq E] in
theorem markedInitial_at (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (p : B × Bool) :
    initialRowEdge (markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1)
      (markedRowOpened net θ (canonicalRequestKey net θ.1 p).1)
      (θ.2.2 (canonicalRequestKey net θ.1 p).1) = some (canonicalRequestKey net θ.1 p).2 ↔
      p.2 ∈ markedOccupied net θ p.1 := by
  have ha := markedRowAvailable_at net θ.1 p
  have ho := markedRowOpened_at net θ p
  change (if markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1
      (θ.2.2 (canonicalRequestKey net θ.1 p).1) &&
      markedRowOpened net θ (canonicalRequestKey net θ.1 p).1 (θ.2.2 (canonicalRequestKey net θ.1 p).1)
      then some (θ.2.2 (canonicalRequestKey net θ.1 p).1) else none) =
      some (canonicalRequestKey net θ.1 p).2 ↔ _
  by_cases hc : θ.2.2 (canonicalRequestKey net θ.1 p).1 = (canonicalRequestKey net θ.1 p).2
  · simp [hc, ha, ho, markedOccupied, canonicalRequestKey] at *
  · split_ifs <;> simp_all [markedOccupied, canonicalRequestKey]

omit [Fintype E] [Fintype R] [Fintype V] in
theorem markedRescue_preserves_base (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) :
    markedBaseEdges net θ ⊆ markedRescueOutput net emb θ σ a := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  have hinit := (markedInitial_at net θ p).2 (Finset.mem_filter.mp hp).2
  have hr := rescueRow_preserves_initial (net.rowShared (canonicalRequestKey net θ.1 p).1)
    (markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1)
    (markedRowOpened net θ (canonicalRequestKey net θ.1 p).1)
    (markedRowBank net emb θ σ (canonicalRequestKey net θ.1 p).1)
    (θ.2.2 (canonicalRequestKey net θ.1 p).1) (a (canonicalRequestKey net θ.1 p).1)
  rw [hinit] at hr
  have hout : markedRowLabels net emb θ σ a (canonicalRequestKey net θ.1 p).1 =
      some (canonicalRequestKey net θ.1 p).2 := by
    rcases hr with h | h
    · cases h
    · exact h.symm
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩, rfl⟩

def columnBool (c : Fin 2) : Bool := decide (c = 1)

theorem columnBool_boolColumn (t : Bool) : columnBool (boolColumn t) = t := by
  cases t <;> rfl

def markedBankEdges (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (σ : BankState V) : Finset E :=
  Finset.univ.filter (fun e => bankPartner σ (emb.rowVertex (net.row e)) =
    emb.columnVertex (net.source e, columnBool (net.column e)))

omit [Fintype B] [Fintype R] [Fintype V] [DecidableEq E] [DecidableEq R] in
theorem canonical_mem_markedBank (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (σ : BankState V) (p : B × Bool) :
    canonicalEdge net u p.1 p.2 ∈ markedBankEdges net emb σ ↔ canonicalBankHit net emb u σ p := by
  have hp := canonicalEdge_spec net u p.1 p.2
  simp [markedBankEdges, hp.1, hp.2.2, columnBool_boolColumn, canonicalBankHit]

omit [Fintype R] [Fintype V] in
theorem markedRescue_preserves_marks (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) :
    markedRescueOutput net emb θ σ a ∩ markedBankEdges net emb σ =
      markedBaseEdges net θ ∩ markedBankEdges net emb σ := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨hR, hT⟩ := Finset.mem_inter.mp he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hR
    have hout := (Finset.mem_filter.mp hp).2
    have hb : markedRowBank net emb θ σ (canonicalRequestKey net θ.1 p).1
        (canonicalRequestKey net θ.1 p).2 = true := by
      rw [markedRowBank_at]
      exact decide_eq_true ((canonical_mem_markedBank net emb θ.1 σ p).1 hT)
    have hinit := rescueRow_preserves_bank (net.rowShared (canonicalRequestKey net θ.1 p).1)
      (markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1)
      (markedRowOpened net θ (canonicalRequestKey net θ.1 p).1)
      (markedRowBank net emb θ σ (canonicalRequestKey net θ.1 p).1)
      (θ.2.2 (canonicalRequestKey net θ.1 p).1) (a (canonicalRequestKey net θ.1 p).1)
      (canonicalRequestKey net θ.1 p).2 (markedRowBank_compatible net emb θ σ _) hout hb
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨p,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (markedInitial_at net θ p).1 hinit⟩, rfl⟩, hT⟩
  · intro e he
    exact Finset.mem_inter.mpr ⟨markedRescue_preserves_base net emb θ σ a (Finset.mem_inter.mp he).1,
      (Finset.mem_inter.mp he).2⟩

omit [Fintype E] [Fintype R] [Fintype V] in
theorem markedRescue_monotone (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a c : R → Bool)
    (hac : ∀ r, a r = true → c r = true) :
    markedRescueOutput net emb θ σ a ⊆ markedRescueOutput net emb θ σ c := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  have hout := (Finset.mem_filter.mp hp).2
  have hr := rescueRow_monotone (net.rowShared (canonicalRequestKey net θ.1 p).1)
    (markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1)
    (markedRowOpened net θ (canonicalRequestKey net θ.1 p).1)
    (markedRowBank net emb θ σ (canonicalRequestKey net θ.1 p).1)
    (θ.2.2 (canonicalRequestKey net θ.1 p).1) (a (canonicalRequestKey net θ.1 p).1)
    (c (canonicalRequestKey net θ.1 p).1) (hac (canonicalRequestKey net θ.1 p).1)
  change optionContained (markedRowLabels net emb θ σ a (canonicalRequestKey net θ.1 p).1)
    (markedRowLabels net emb θ σ c (canonicalRequestKey net θ.1 p).1) at hr
  rw [hout] at hr
  have hout' : markedRowLabels net emb θ σ c (canonicalRequestKey net θ.1 p).1 =
      some (canonicalRequestKey net θ.1 p).2 := by
    rcases hr with hh | hh
    · cases hh
    · exact hh.symm
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout'⟩, rfl⟩


omit [Fintype E] [Fintype R] [Fintype V] in
theorem markedRescue_compatible (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) :
    compatibleSet (physicalCompatible net.toPhysicalIncidence) (markedRescueOutput net emb θ σ a) := by
  intro e he f hf hef
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
  have hP := (Finset.mem_filter.mp hp).2
  have hQ := (Finset.mem_filter.mp hq).2
  have hpq : p ≠ q := by intro hh; exact hef (congrArg (fun p => canonicalEdge net θ.1 p.1 p.2) hh)
  have hrow : (canonicalRequestKey net θ.1 p).1 ≠ (canonicalRequestKey net θ.1 q).1 := by
    intro hr
    have hl : (canonicalRequestKey net θ.1 p).2 = (canonicalRequestKey net θ.1 q).2 := by
      apply Option.some.inj
      exact hP.symm.trans (by simpa only [hr] using hQ)
    exact hpq (canonicalRequestKey_injective net θ.1 (Prod.ext hr hl))
  have hpSpec := canonicalEdge_spec net θ.1 p.1 p.2
  have hqSpec := canonicalEdge_spec net θ.1 q.1 q.2
  refine ⟨hrow, ?_⟩
  by_cases hs : net.source (canonicalEdge net θ.1 p.1 p.2) = net.source (canonicalEdge net θ.1 q.1 q.2)
  · right
    intro hc
    have hb : p.1 = q.1 := hpSpec.1.symm.trans (hs.trans hqSpec.1)
    have ht : p.2 = q.2 := boolColumn_injective (hpSpec.2.2.symm.trans (hc.trans hqSpec.2.2))
    exact hpq (Prod.ext hb ht)
  · exact Or.inl hs

end PoissonReserve.R019
