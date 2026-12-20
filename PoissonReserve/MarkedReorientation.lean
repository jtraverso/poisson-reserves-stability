module

public import PoissonReserve.MarkedRescueLaw
public import PoissonReserve.ConcreteCompletionPosterior

/-! Column reorientation of the actual six-injection lift. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def injectionFlip (u : InjectionState) : InjectionState :=
  match u.val with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3

theorem injectionFlip_involutive : Function.Involutive injectionFlip := by
  change ∀ u, injectionFlip (injectionFlip u) = u
  decide +kernel

theorem injectionFlip_row : ∀ (u : InjectionState) (t : Bool),
    injectionRow (injectionFlip u) (boolColumn t) = injectionRow u (boolColumn (!t)) := by
  decide +kernel

theorem injectionFlip_omitted : ∀ u : InjectionState, omittedRow (injectionFlip u) = omittedRow u := by
  decide +kernel

def reorientedSlot (z t : Bool) : Bool := if z then !t else t

theorem reorientedSlot_involutive (z : Bool) : Function.Involutive (reorientedSlot z) := by
  intro t
  cases z <;> cases t <;> rfl

def markedReorient {B R : Type*} (z : B → Bool) (θ : MarkedAuxiliary B R) : MarkedAuxiliary B R :=
  (fun i => if z i then injectionFlip (θ.1 i) else θ.1 i, θ.2)

theorem markedReorient_involutive {B R : Type*} (z : B → Bool) : Function.Involutive (@markedReorient B R z) := by
  intro θ
  apply Prod.ext
  · funext i
    cases hz : z i
    · simp [markedReorient, hz]
    · simpa [markedReorient, hz] using injectionFlip_involutive (θ.1 i)
  · rfl

def markedReorientEquiv {B R : Type*} (z : B → Bool) : MarkedAuxiliary B R ≃ MarkedAuxiliary B R :=
  ⟨markedReorient z, markedReorient z, markedReorient_involutive z, markedReorient_involutive z⟩

theorem markedAuxiliaryWeight_reorient {B R : Type*} [Fintype B] [Fintype R]
    (z : B → Bool) (θ : MarkedAuxiliary B R) :
    markedAuxiliaryWeight (markedReorient z θ) = markedAuxiliaryWeight θ := rfl

variable {E B R V : Type*}

theorem canonicalEdge_reorient_row (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (z : B → Bool) (i : B) (t : Bool) :
    net.row (canonicalEdge net (markedReorient z θ).1 i t) =
      net.row (canonicalEdge net θ.1 i (reorientedSlot (z i) t)) := by
  have hn := canonicalEdge_spec net (markedReorient z θ).1 i t
  have ho := canonicalEdge_spec net θ.1 i (reorientedSlot (z i) t)
  apply (net.rowSlot i _ _ (Or.inl hn.1) (Or.inl ho.1)).mp
  rw [hn.2.1,ho.2.1]
  cases hz : z i <;> simp [markedReorient, reorientedSlot, hz, injectionFlip_row]

theorem canonicalEdge_reorient_label (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (z : B → Bool) (i : B) (t : Bool) :
    net.label (canonicalEdge net (markedReorient z θ).1 i t) =
      net.label (canonicalEdge net θ.1 i (reorientedSlot (z i) t)) := by
  exact net.labelSameSource _ _ (canonicalEdge_reorient_row net θ z i t)
    ((canonicalEdge_spec net (markedReorient z θ).1 i t).1.trans
      (canonicalEdge_spec net θ.1 i (reorientedSlot (z i) t)).1.symm)

theorem markedOccupied_reorient_mem (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (z : B → Bool) (i : B) (t : Bool) :
    t ∈ markedOccupied net (markedReorient z θ) i ↔
      reorientedSlot (z i) t ∈ markedOccupied net θ i := by
  simp only [markedOccupied, Finset.mem_filter, Finset.mem_univ, true_and,
    canonicalEdge_reorient_row, canonicalEdge_reorient_label]
  rfl

def markedOwnsRow (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (i : B) (r : R) : Prop :=
  ∃ t ∈ markedOccupied net θ i, net.row (canonicalEdge net θ.1 i t) = r

theorem markedOwnsRow_reorient (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (z : B → Bool) (i : B) (r : R) :
    markedOwnsRow net (markedReorient z θ) i r ↔ markedOwnsRow net θ i r := by
  unfold markedOwnsRow
  simp only [markedOccupied_reorient_mem, canonicalEdge_reorient_row]
  constructor
  · rintro ⟨t,ht,hr⟩
    exact ⟨reorientedSlot (z i) t,ht,hr⟩
  · rintro ⟨t,ht,hr⟩
    refine ⟨reorientedSlot (z i) t,?_,?_⟩
    · rw [reorientedSlot_involutive (z i) t]
      exact ht
    · rw [reorientedSlot_involutive (z i) t]
      exact hr

theorem completionGood_reorient (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (z : B → Bool) (i : B) (σ : BankState V) :
    completionGood (markedOwnedColumnData net emb (markedReorient z θ)) i σ ↔
      if z i then completionBad (markedOwnedColumnData net emb θ) i σ
      else completionGood (markedOwnedColumnData net emb θ) i σ := by
  unfold completionGood completionBad
  change (∃ t ∈ markedOccupied net (markedReorient z θ) i,
    bankPartner σ (emb.rowVertex (net.row (canonicalEdge net (markedReorient z θ).1 i t))) =
      emb.columnVertex (i,t)) ↔ _
  simp only [markedOccupied_reorient_mem, canonicalEdge_reorient_row]
  cases z i <;> simp [reorientedSlot, markedOwnedColumnData, Bool.exists_bool, or_comm]

theorem completionBad_reorient (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (z : B → Bool) (i : B) (σ : BankState V) :
    completionBad (markedOwnedColumnData net emb (markedReorient z θ)) i σ ↔
      if z i then completionGood (markedOwnedColumnData net emb θ) i σ
      else completionBad (markedOwnedColumnData net emb θ) i σ := by
  unfold completionGood completionBad
  change (∃ t ∈ markedOccupied net (markedReorient z θ) i,
    bankPartner σ (emb.rowVertex (net.row (canonicalEdge net (markedReorient z θ).1 i t))) =
      emb.columnVertex (i,!t)) ↔ _
  simp only [markedOccupied_reorient_mem, canonicalEdge_reorient_row]
  cases z i <;> simp [reorientedSlot, markedOwnedColumnData, Bool.exists_bool, or_comm]

theorem completionKappa_reorient (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (z : B → Bool) (i : B) (σ : BankState V) :
    completionKappa (markedOwnedColumnData net emb (markedReorient z θ)) i σ =
      orientedCompletionKappa (markedOwnedColumnData net emb θ) z i σ := by
  have hn := completionGood_not_bad (markedOwnedColumnData net emb θ) i σ
  unfold completionKappa orientedCompletionKappa
  rw [completionGood_reorient, completionBad_reorient]
  cases hz : z i <;>
    by_cases hg : completionGood (markedOwnedColumnData net emb θ) i σ <;>
    by_cases hb : completionBad (markedOwnedColumnData net emb θ) i σ <;>
    simp_all [completionKappa]
  all_goals norm_num

theorem orientationCompletionWeight_reorient (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (z : B → Bool) (i : B) (σ : BankState V) :
    orientationCompletionWeight (markedOwnedColumnData net emb θ) i σ (z i) =
      completionKappa (markedOwnedColumnData net emb (markedReorient z θ)) i σ / 2 := by
  rw [orientationCompletionWeight_eq, completionKappa_reorient]

end PoissonReserve.R019
