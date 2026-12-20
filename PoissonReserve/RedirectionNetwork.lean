module

public import PoissonReserve.RedirectionLaw


@[expose] public section

open scoped BigOperators

namespace PoissonReserve.R019

open PoissonReserve.R018

structure RedirectionIncidence (E B : Type*) where
  source : E → B
  requester : E → Option B
  column : E → Fin 2
  slot : B → E → Fin 3
  noLoop : ∀ e, requester e ≠ some (source e)
  columnInjective : ∀ e f, source e = source f → column e = column f → e = f
  rowInjective : ∀ b e f, (source e = b ∨ requester e = some b) →
    (source f = b ∨ requester f = some b) → slot b e = slot b f → e = f

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

def blockAssignments (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    Finset LocalAssignment :=
  (outgoingEdges net.source A b).image (fun e => (net.column e, net.slot b e))

def blockIncomingRows (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    Finset (Fin 3) :=
  (incomingEdges net.requester A b).image (net.slot b)

omit [Fintype E] [Fintype B] [DecidableEq E] in
theorem blockAssignments_card (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    (blockAssignments net A b).card = (outgoingEdges net.source A b).card := by
  unfold blockAssignments
  apply Finset.card_image_of_injOn
  intro e he f hf hef
  apply net.columnInjective e f
  · exact (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
  · exact congrArg Prod.fst hef

omit [Fintype E] [Fintype B] [DecidableEq E] in
theorem blockIncomingRows_card (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    (blockIncomingRows net A b).card = (incomingEdges net.requester A b).card := by
  unfold blockIncomingRows
  apply Finset.card_image_of_injOn
  intro e he f hf hef
  exact net.rowInjective b e f (Or.inr (Finset.mem_filter.mp he).2)
    (Or.inr (Finset.mem_filter.mp hf).2) hef

omit [Fintype B] in
theorem blockAssignments_compatible (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    localAssignmentsCompatible (blockAssignments net A b) (blockIncomingRows net A b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blockAssignments_card]
    apply le_trans (Finset.card_le_card (show outgoingEdges net.source A b ⊆
      outgoingEdges net.source Finset.univ b from fun e he => by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩))
    exact source_column_capacity net.source net.column net.columnInjective b
  · rw [blockAssignments_card, blockIncomingRows_card,
      outgoing_incoming_card net.source net.requester net.noLoop]
    apply le_trans (Finset.card_le_card (show
      A.filter (fun e => net.source e = b ∨ net.requester e = some b) ⊆
      Finset.univ.filter (fun e => net.source e = b ∨ net.requester e = some b) from
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩))
    exact block_row_capacity net.source net.requester net.slot net.rowInjective b
  · intro p hp q hq hpq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hq
    have hes := (Finset.mem_filter.mp he).2
    have hfs := (Finset.mem_filter.mp hf).2
    have hef : e = f := by
      rcases hpq with hc | hr
      · exact net.columnInjective e f (hes.trans hfs.symm) hc
      · exact net.rowInjective b e f (Or.inl hes) (Or.inl hfs) hr
    simp [hef]
  · intro p hp hpL
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨f, hf, hslot⟩ := Finset.mem_image.mp hpL
    have hes := (Finset.mem_filter.mp he).2
    have hft := (Finset.mem_filter.mp hf).2
    have hef : e = f := net.rowInjective b e f (Or.inl hes) (Or.inr hft) hslot.symm
    exact net.noLoop e (by simpa [← hef, hes] using hft)

noncomputable section

def rowRate (net : RedirectionIncidence E B) (h : ℝ) (e : E) : ℝ :=
  match net.requester e with | none => h/3 | some _ => h

def omittedAt (net : RedirectionIncidence E B) (u : B → InjectionState) (e : E) : Bool :=
  match net.requester e with
  | none => true
  | some b => decide (omittedRow (u b) = net.slot b e)

def edgeSelected (net : RedirectionIncidence E B) (u : B → InjectionState)
    (e : E) (z : Bool × Bool) : Prop :=
  injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e ∧
    rowSelected (omittedAt net u e) z

instance (net : RedirectionIncidence E B) (u : B → InjectionState)
    (e : E) (z : Bool × Bool) : Decidable (edgeSelected net u e z) := by
  unfold edgeSelected
  infer_instance

def redirectionWeight (net : RedirectionIncidence E B) (h : ℝ)
    (ω : (B → InjectionState) × (E → Bool × Bool)) : ℝ :=
  injectionProductWeight ω.1 * productChoiceWeight (fun e => rowChoiceWeight (rowRate net h e)) ω.2

def redirectionOutput (net : RedirectionIncidence E B)
    (ω : (B → InjectionState) × (E → Bool × Bool)) : Finset E :=
  selectedChoices (edgeSelected net ω.1) ω.2

def redirectionInclusion (net : RedirectionIncidence E B) (h : ℝ) (A : Finset E) : ℝ :=
  PoissonReserve.inclusionMass (redirectionWeight net h) (redirectionOutput net) A

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem rowRate_bounds (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (e : E) : 0 ≤ rowRate net h e ∧ rowRate net h e ≤ 1 := by
  unfold rowRate
  split <;> constructor <;> linarith

theorem redirectionWeight_probability (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    PoissonReserve.probabilityWeights (redirectionWeight net h) := by
  have hu := @injectionProductWeight_probability B _ _
  have hz := productChoiceWeight_probability (fun e => rowChoiceWeight (rowRate net h e))
    (fun e => rowChoiceWeight_probability _ (rowRate_bounds net h h0 h1 e).1
      (rowRate_bounds net h h0 h1 e).2)
  constructor
  · intro ω
    exact mul_nonneg (hu.1 ω.1) (hz.1 ω.2)
  · unfold redirectionWeight
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hz.2, mul_one, hu.2]

theorem redirectionInclusion_empty (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) : redirectionInclusion net h ∅ = 1 :=
  PoissonReserve.inclusionMass_empty _ _ (redirectionWeight_probability net h h0 h1)

end
end PoissonReserve.R019
