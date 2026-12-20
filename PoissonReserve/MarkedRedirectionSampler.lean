module

public import PoissonReserve.MarkedRescueLaw
public import PoissonReserve.MarkedCandidateAvailability
public import PoissonReserve.MarkedRequirementIntegration


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq R] [DecidableEq V]

def markedRedirectionRowPlan (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (r : R) : RescueRowPlan :=
  rescueRowPlan false (markedRowAvailable net θ.1 r) (markedRowOpened net θ r)
    (markedRowBank net emb θ σ r) (θ.2.2 r)

def markedRedirectionRowLabels (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) (r : R) : Option Bool :=
  rescueRowOutput (markedRedirectionRowPlan net emb θ σ r) (a r)

def markedRedirectionOutput (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) : Finset E :=
  (Finset.univ.filter (fun p : B × Bool =>
    markedRedirectionRowLabels net emb θ σ a (canonicalRequestKey net θ.1 p).1 = some (canonicalRequestKey net θ.1 p).2)).image
      (fun p => canonicalEdge net θ.1 p.1 p.2)

omit [Fintype E] [Fintype R] [Fintype V] in
theorem markedRedirection_preserves_base (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) :
    markedBaseEdges net θ ⊆ markedRedirectionOutput net emb θ σ a := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  have hinit := (markedInitial_at net θ p).2 (Finset.mem_filter.mp hp).2
  have hr := rescueRow_preserves_initial false
    (markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1)
    (markedRowOpened net θ (canonicalRequestKey net θ.1 p).1)
    (markedRowBank net emb θ σ (canonicalRequestKey net θ.1 p).1)
    (θ.2.2 (canonicalRequestKey net θ.1 p).1) (a (canonicalRequestKey net θ.1 p).1)
  rw [hinit] at hr
  have hout : markedRedirectionRowLabels net emb θ σ a (canonicalRequestKey net θ.1 p).1 =
      some (canonicalRequestKey net θ.1 p).2 := by
    rcases hr with h | h
    · cases h
    · exact h.symm
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩, rfl⟩

omit [Fintype R] [Fintype V] in
theorem markedRedirection_preserves_marks (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) :
    markedRedirectionOutput net emb θ σ a ∩ markedBankEdges net emb σ =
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
    have hinit := rescueRow_preserves_bank false
      (markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1)
      (markedRowOpened net θ (canonicalRequestKey net θ.1 p).1)
      (markedRowBank net emb θ σ (canonicalRequestKey net θ.1 p).1)
      (θ.2.2 (canonicalRequestKey net θ.1 p).1) (a (canonicalRequestKey net θ.1 p).1)
      (canonicalRequestKey net θ.1 p).2 (markedRowBank_compatible net emb θ σ _) hout hb
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨p,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (markedInitial_at net θ p).1 hinit⟩, rfl⟩, hT⟩
  · intro e he
    exact Finset.mem_inter.mpr ⟨markedRedirection_preserves_base net emb θ σ a (Finset.mem_inter.mp he).1,
      (Finset.mem_inter.mp he).2⟩

omit [Fintype E] [Fintype R] [Fintype V] in
theorem markedRedirection_monotone (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a c : R → Bool)
    (hac : ∀ r, a r = true → c r = true) :
    markedRedirectionOutput net emb θ σ a ⊆ markedRedirectionOutput net emb θ σ c := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  have hout := (Finset.mem_filter.mp hp).2
  have hr := rescueRow_monotone false
    (markedRowAvailable net θ.1 (canonicalRequestKey net θ.1 p).1)
    (markedRowOpened net θ (canonicalRequestKey net θ.1 p).1)
    (markedRowBank net emb θ σ (canonicalRequestKey net θ.1 p).1)
    (θ.2.2 (canonicalRequestKey net θ.1 p).1) (a (canonicalRequestKey net θ.1 p).1)
    (c (canonicalRequestKey net θ.1 p).1) (hac (canonicalRequestKey net θ.1 p).1)
  change optionContained (markedRedirectionRowLabels net emb θ σ a (canonicalRequestKey net θ.1 p).1)
    (markedRedirectionRowLabels net emb θ σ c (canonicalRequestKey net θ.1 p).1) at hr
  rw [hout] at hr
  have hout' : markedRedirectionRowLabels net emb θ σ c (canonicalRequestKey net θ.1 p).1 =
      some (canonicalRequestKey net θ.1 p).2 := by
    rcases hr with hh | hh
    · cases hh
    · exact hh.symm
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout'⟩, rfl⟩


omit [Fintype E] [Fintype R] [Fintype V] in
theorem markedRedirection_compatible (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) (a : R → Bool) :
    compatibleSet (physicalCompatible net.toPhysicalIncidence) (markedRedirectionOutput net emb θ σ a) := by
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


omit [Fintype E] [Fintype R] [Fintype V] in
theorem markedRedirection_mem_iff (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (a : R → Bool) (e : E) :
    e ∈ markedRedirectionOutput net emb θ σ a ↔ physicalCanonical net θ.1 e ∧
      markedRedirectionRowLabels net emb θ σ a (net.row e) = some (net.label e) := by
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    exact ⟨canonicalEdge_is_realized net θ.1 p.1 p.2, (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨he,hl⟩
    have hc := canonicalEdge_of_realized net θ.1 e he
    apply Finset.mem_image.mpr
    refine ⟨(net.source e,columnBool (net.column e)), ?_, hc⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [canonicalRequestKey, hc] using hl

theorem redirectionRow_characterization :
    ∀ (available opened bank : Bool → Bool) (chosen active side : Bool),
      rescueRowOutput (rescueRowPlan false available opened bank chosen) active = some side ↔
      available side = true ∧ ((chosen = side ∧ (bank side = false ∨ opened side = true)) ∨
        (chosen = !side ∧ available chosen = false ∧ bank side = false ∧ active = true)) := by
  decide +kernel

end PoissonReserve.R019
