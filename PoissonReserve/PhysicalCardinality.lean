module

public import PoissonReserve.ConcreteBlockSampler
public import PoissonReserve.PhysicalRestriction


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

variable {E B R V : Type*}

def blockRowEdge (net : CompletePhysicalIncidence E B R) (b : B) (r : Fin 3) : E :=
  Classical.choose (net.complete b r 0)

theorem blockRowEdge_spec (net : CompletePhysicalIncidence E B R) (b : B) (r : Fin 3) :
    net.source (blockRowEdge net b r) = b ∧ net.slot b (blockRowEdge net b r) = r ∧
      net.column (blockRowEdge net b r) = 0 := Classical.choose_spec (net.complete b r 0)

def blockRowKey (net : CompletePhysicalIncidence E B R) (p : B × Fin 3) : R × Bool :=
  (net.row (blockRowEdge net p.1 p.2), net.label (blockRowEdge net p.1 p.2))

theorem blockRowKey_injective (net : CompletePhysicalIncidence E B R) :
    Function.Injective (blockRowKey net) := by
  rintro ⟨b,r⟩ ⟨c,t⟩ h
  have hr := congrArg Prod.fst h
  have hl := congrArg Prod.snd h
  have hp := blockRowEdge_spec net b r
  have hq := blockRowEdge_spec net c t
  have hb : b = c := by
    by_contra hbc
    exact net.labelDistinctSource _ _ hr (by simpa [hp.1, hq.1] using hbc) hl
  subst c
  have hs := (net.rowSlot b _ _ (Or.inl hp.1) (Or.inl hq.1)).mpr hr
  rw [hp.2.1, hq.2.1] at hs
  exact Prod.ext rfl hs

variable [Fintype B] [Fintype R] [Fintype V]

theorem complete_block_row_count (net : CompletePhysicalIncidence E B R) :
    3*Fintype.card B ≤ 2*Fintype.card R := by
  have h := Fintype.card_le_of_injective (blockRowKey net) (blockRowKey_injective net)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using h

theorem embedded_vertex_count (emb : PhysicalVertexEmbedding B R V) :
    Fintype.card R + 2*Fintype.card B ≤ Fintype.card V := by
  let f : R ⊕ (B × Bool) → V := Sum.elim emb.rowVertex emb.columnVertex
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | inl r =>
        cases y with
        | inl s => exact congrArg Sum.inl (emb.rowVertex.injective h)
        | inr p => exact (emb.disjoint r p.1 p.2 h).elim
    | inr p =>
        cases y with
        | inl r => exact (emb.disjoint r p.1 p.2 h.symm).elim
        | inr q => exact congrArg Sum.inr (emb.columnVertex.injective h)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] using hc

theorem physical_block_vertex_count (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) : 7*Fintype.card B ≤ 2*Fintype.card V := by
  have hrows := complete_block_row_count net
  have hverts := embedded_vertex_count emb
  omega

variable [DecidableEq E]

omit [Fintype B] in
theorem physical_compatible_card_le_rows (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) : S.card ≤ Fintype.card R := by
  have h := Fintype.card_le_of_injective (fun e : S => net.row e.val) (compatible_row_injective net S hS)
  simpa only [Fintype.card_coe] using h

omit [Fintype R] in
theorem physical_compatible_card_le_columns (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) : S.card ≤ 2*Fintype.card B := by
  let small := restrictIncidence net S hS
  have h := R018.compatible_support_rank small.source small.column small.columnInjective
  simpa only [Fintype.card_coe] using h

theorem physical_compatible_vertex_room (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) :
    S.card + 2*Fintype.card B ≤ Fintype.card V := by
  have hr := physical_compatible_card_le_rows net.toPhysicalIncidence S hS
  have hv := embedded_vertex_count emb
  omega

theorem physical_scalar_domain (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (d j : ℕ) (hd : d+1 = Fintype.card V) (hj : j ≤ S.card) :
    j ≤ 2*Fintype.card B ∧ j ≤ d+1-2*Fintype.card B ∧ 7*Fintype.card B ≤ 2*(d+1) := by
  have hc := physical_compatible_card_le_columns net.toPhysicalIncidence S hS
  have hr := physical_compatible_vertex_room net emb S hS
  have hv := physical_block_vertex_count net emb
  omega

end PoissonReserve.R019
