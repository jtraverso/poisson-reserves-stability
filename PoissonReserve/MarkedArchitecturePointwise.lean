module

public import PoissonReserve.MarkedRequirementIntegration
public import PoissonReserve.SharedRowGeometry
public import PoissonReserve.RescueArchitectureRow


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

def physicalRowSlice (net : CompletePhysicalIncidence E B R) (r : R) (S : Finset E) : Finset E :=
  S.filter (fun e => net.row e = r)

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq B] in
theorem physicalRowSlice_card_le_one (net : CompletePhysicalIncidence E B R) (r : R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) :
    (physicalRowSlice net r S).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨he,her⟩ := Finset.mem_filter.mp he
  obtain ⟨hf,hfr⟩ := Finset.mem_filter.mp hf
  by_contra hne
  exact (hS e he f hf hne).1 (her.trans hfr.symm)

omit [Fintype E] [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem canonical_mem_markedBase (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (p : B × Bool) :
    canonicalEdge net θ.1 p.1 p.2 ∈ markedBaseEdges net θ ↔ p.2 ∈ markedOccupied net θ p.1 := by
  constructor
  · intro he
    obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp he
    have hqp := canonicalEdge_injective net θ.1 heq
    subst q
    exact (Finset.mem_filter.mp hq).2
  · intro hp
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩

omit [Fintype R] [Fintype V] [DecidableEq B] in
theorem markedFullShared_covers_safe (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (e : E) (hshared : net.rowShared (net.row e) = true)
    (hcanon : physicalCanonical net θ.1 e)
    (hsafe : e ∉ markedBankEdges net emb σ ∨ e ∈ markedBaseEdges net θ) :
    (physicalRowSlice net (net.row e) (markedRescueOutput net emb θ σ (fun _ => true))).Nonempty := by
  let p : B × Bool := (net.source e,columnBool (net.column e))
  have he : canonicalEdge net θ.1 p.1 p.2 = e := canonicalEdge_of_realized net θ.1 e hcanon
  have hk : canonicalRequestKey net θ.1 p = (net.row e,net.label e) := by
    simp only [canonicalRequestKey, he]
  have ha : markedRowAvailable net θ.1 (net.row e) (net.label e) = true := by
    simpa only [hk] using markedRowAvailable_at net θ.1 p
  have hs : markedRowBank net emb θ σ (net.row e) (net.label e) = false ∨
      initialRowEdge (markedRowAvailable net θ.1 (net.row e)) (markedRowOpened net θ (net.row e))
        (θ.2.2 (net.row e)) = some (net.label e) := by
    rcases hsafe with hnot | hbase
    · left
      have hhit : ¬ canonicalBankHit net emb θ.1 σ p := by
        intro hh
        apply hnot
        rw [← he]
        exact (canonical_mem_markedBank net emb θ.1 σ p).2 hh
      have hb := markedRowBank_at net emb θ σ p
      simpa only [hk, decide_eq_false hhit] using hb
    · right
      have hp : p.2 ∈ markedOccupied net θ p.1 := (canonical_mem_markedBase net θ p).1 (he.symm ▸ hbase)
      simpa only [hk] using (markedInitial_at net θ p).2 hp
  have hfull := rescueRow_shared_maximal (markedRowAvailable net θ.1 (net.row e))
    (markedRowOpened net θ (net.row e)) (markedRowBank net emb θ σ (net.row e))
    (θ.2.2 (net.row e)) (net.label e) (markedRowBank_compatible net emb θ σ (net.row e)) ha hs
  have hfull' : (rescueRowOutput (markedRowPlan net emb θ σ (net.row e)) true).isSome = true := by
    simpa only [markedRowPlan,hshared] using hfull
  cases hout : rescueRowOutput (markedRowPlan net emb θ σ (net.row e)) true with
  | none => simp only [hout, Option.isSome_none, Bool.false_eq_true] at hfull'
  | some side =>
      have havail := rescueRow_available (net.rowShared (net.row e))
        (markedRowAvailable net θ.1 (net.row e)) (markedRowOpened net θ (net.row e))
        (markedRowBank net emb θ σ (net.row e)) (θ.2.2 (net.row e)) true side hout
      obtain ⟨q,hq⟩ := of_decide_eq_true havail
      refine ⟨canonicalEdge net θ.1 q.1 q.2, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · apply Finset.mem_image.mpr
        refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
        simpa only [markedRowLabels,hq] using hout
      · exact congrArg Prod.fst hq

omit [Fintype R] [Fintype V] [DecidableEq B] in
theorem markedArchitecture_row_card_le_full (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (r : R) (hr : net.rowShared r = true) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hcanon : ∀ e ∈ S, physicalCanonical net θ.1 e)
    (hmarks : S ∩ markedBankEdges net emb σ ⊆ markedBaseEdges net θ) :
    (physicalRowSlice net r S).card ≤
      (physicalRowSlice net r (markedRescueOutput net emb θ σ (fun _ => true))).card := by
  by_cases hz : (physicalRowSlice net r S).Nonempty
  · obtain ⟨e,he⟩ := hz
    obtain ⟨he,her⟩ := Finset.mem_filter.mp he
    have hsafe : e ∉ markedBankEdges net emb σ ∨ e ∈ markedBaseEdges net θ := by
      by_cases hb : e ∈ markedBankEdges net emb σ
      · exact Or.inr (hmarks (Finset.mem_inter.mpr ⟨he,hb⟩))
      · exact Or.inl hb
    have hout := markedFullShared_covers_safe net emb θ σ e (her.symm ▸ hr) (hcanon e he) hsafe
    rw [her] at hout
    exact (physicalRowSlice_card_le_one net r S hS).trans (Nat.one_le_iff_ne_zero.mpr
      (Finset.card_ne_zero.mpr hout))
  · have hh : physicalRowSlice net r S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hz
    simp only [hh, Finset.card_empty, Nat.zero_le]

end PoissonReserve.R019
