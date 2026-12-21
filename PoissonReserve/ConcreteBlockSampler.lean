module

public import PoissonReserve.PhysicalRedirection
public import PoissonReserve.MarkedCompletionDensity


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def boolColumn (t : Bool) : Fin 2 := if t then 1 else 0

theorem boolColumn_injective : Function.Injective boolColumn := by
  intro t u h
  cases t <;> cases u <;> simp_all [boolColumn]

/-- Complete physical K3,2 blocks; vertex embeddings are separate so the bank
may contain additional vertices. -/
structure CompletePhysicalIncidence (E B R : Type*) extends PhysicalIncidence E B R where
  complete : ∀ b : B, ∀ r : Fin 3, ∀ c : Fin 2,
    ∃ e, source e = b ∧ slot b e = r ∧ column e = c

structure PhysicalVertexEmbedding (B R V : Type*) where
  rowVertex : R ↪ V
  columnVertex : B × Bool ↪ V
  disjoint : ∀ r b t, rowVertex r ≠ columnVertex (b,t)

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

def canonicalEdge (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (b : B) (t : Bool) : E :=
  Classical.choose (net.complete b (injectionRow (u b) (boolColumn t)) (boolColumn t))

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem canonicalEdge_spec (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (b : B) (t : Bool) :
    net.source (canonicalEdge net u b t) = b ∧
    net.slot b (canonicalEdge net u b t) = injectionRow (u b) (boolColumn t) ∧
    net.column (canonicalEdge net u b t) = boolColumn t :=
  Classical.choose_spec (net.complete b (injectionRow (u b) (boolColumn t)) (boolColumn t))

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem canonicalEdge_row_injective (net : CompletePhysicalIncidence E B R)
    (u : B → InjectionState) (b : B) :
    Function.Injective (fun t => net.row (canonicalEdge net u b t)) := by
  intro t v hr
  have ht := canonicalEdge_spec net u b t
  have hv := canonicalEdge_spec net u b v
  have hslot := (net.rowSlot b _ _ (Or.inl ht.1) (Or.inl hv.1)).mpr hr
  rw [ht.2.1, hv.2.1] at hslot
  exact boolColumn_injective (injection_injective (u b) hslot)

abbrev MarkedAuxiliary (B R : Type*) := (B → InjectionState) × ((B → Bool) × (R → Bool))

def markedOccupied (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R) (b : B) : Finset Bool :=
  Finset.univ.filter (fun t => θ.2.1 b = true ∧
    θ.2.2 (net.row (canonicalEdge net θ.1 b t)) = net.label (canonicalEdge net θ.1 b t))

def markedOwnedColumnData (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) : OwnedColumnData B V where
  column := emb.columnVertex
  occupied := markedOccupied net θ
  row b t := emb.rowVertex (net.row (canonicalEdge net θ.1 b t))
  row_injective b _t _v _ _ h := canonicalEdge_row_injective net θ.1 b (emb.rowVertex.injective h)
  row_column_ne _b _t _ j v := emb.disjoint _ j v

def markedBaseEdges (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R) : Finset E :=
  (Finset.univ.filter (fun p : B × Bool => p.2 ∈ markedOccupied net θ p.1)).image
    (fun p => canonicalEdge net θ.1 p.1 p.2)

open scoped PoissonReserve.WeightNumerals in
def markedAuxiliaryWeight (θ : MarkedAuxiliary B R) : ℝ :=
  injectionProductWeight θ.1 *
    productChoiceWeight (fun _p : B => fun z : Bool => if z then (3/4 : ℝ) else 1/4) θ.2.1 *
    productChoiceWeight (fun _r : R => fun _z : Bool => (1/2 : ℝ)) θ.2.2

omit [Fintype E] [DecidableEq E] in
theorem markedAuxiliaryWeight_probability : probabilityWeights (@markedAuxiliaryWeight B R _ _) := by
  have hg : probabilityWeights (productChoiceWeight
      (fun _p : B => fun z : Bool => if z then (3/4 : ℝ) else 1/4)) := by
    apply productChoiceWeight_probability
    intro p
    constructor
    · intro z
      cases z <;> norm_num
    · norm_num
  have hc : probabilityWeights (productChoiceWeight (fun _r : R => fun _z : Bool => (1/2 : ℝ))) := by
    apply productChoiceWeight_probability
    intro r
    constructor
    · intro z
      norm_num
    · norm_num
  constructor
  · intro θ
    exact mul_nonneg (mul_nonneg (injectionProductWeight_probability.1 _) (hg.1 _)) (hc.1 _)
  · unfold markedAuxiliaryWeight
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hc.2]
    simp only [mul_one]
    simp_rw [← Finset.mul_sum, hg.2]
    simpa only [mul_one] using injectionProductWeight_probability.2


omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem canonicalEdge_injective (net : CompletePhysicalIncidence E B R) (u : B → InjectionState) :
    Function.Injective (fun p : B × Bool => canonicalEdge net u p.1 p.2) := by
  intro p q hpq
  have hp := canonicalEdge_spec net u p.1 p.2
  have hq := canonicalEdge_spec net u q.1 q.2
  apply Prod.ext
  · exact hp.1.symm.trans ((congrArg net.source hpq).trans hq.1)
  · apply boolColumn_injective
    exact hp.2.2.symm.trans ((congrArg net.column hpq).trans hq.2.2)

def markedBasePhysicalSample (θ : MarkedAuxiliary B R) : PhysicalSample B R :=
  (θ.1, fun r => (θ.2.2 r, false))

omit [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem markedBase_subset_physical (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R) :
    markedBaseEdges net θ ⊆ physicalOutput net.toPhysicalIncidence (markedBasePhysicalSample θ) := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  have hocc := (Finset.mem_filter.mp hp).2
  have hcat := (Finset.mem_filter.mp hocc).2.2
  have hspec := canonicalEdge_spec net θ.1 p.1 p.2
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  constructor
  · simpa only [markedBasePhysicalSample, hspec.1, hspec.2.2] using hspec.2.1.symm
  · apply Or.inl
    simp [markedBasePhysicalSample, orientChoice, hcat]

omit [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem markedBase_compatible (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R) :
    compatibleSet (physicalCompatible net.toPhysicalIncidence) (markedBaseEdges net θ) := by
  intro e he f hf hef
  exact physical_selected_compatible net.toPhysicalIncidence (markedBasePhysicalSample θ) e f
    (markedBase_subset_physical net θ he) (markedBase_subset_physical net θ hf) hef

omit [DecidableEq B] [DecidableEq R] in
theorem markedBase_lawCompatible (net : CompletePhysicalIncidence E B R) :
    lawCompatible (physicalCompatible net.toPhysicalIncidence) markedAuxiliaryWeight (markedBaseEdges net) := by
  intro θ _
  exact markedBase_compatible net θ

end PoissonReserve.R019
