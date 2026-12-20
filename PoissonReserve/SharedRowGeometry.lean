module

public import PoissonReserve.MarkedCandidateAvailability


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

variable {E B R : Type*}

def rowArchitectureEdge (net : CompletePhysicalIncidence E B R) (e : E) (b : B)
    (_hb : net.source e = b ∨ net.requester e = some b) (c : Fin 2) : E :=
  Classical.choose (net.complete b (net.slot b e) c)

theorem rowArchitectureEdge_spec (net : CompletePhysicalIncidence E B R) (e : E) (b : B)
    (hb : net.source e = b ∨ net.requester e = some b) (c : Fin 2) :
    net.source (rowArchitectureEdge net e b hb c) = b ∧
    net.column (rowArchitectureEdge net e b hb c) = c ∧
    net.row (rowArchitectureEdge net e b hb c) = net.row e := by
  have hs := Classical.choose_spec (net.complete b (net.slot b e) c)
  refine ⟨hs.1, hs.2.2, ?_⟩
  exact (net.rowSlot b _ e (Or.inl hs.1) hb).mp hs.2.1

def sharedRowEdge (net : CompletePhysicalIncidence E B R) (e : E) (j : B)
    (hj : net.requester e = some j) (q : Bool × Fin 2) : E :=
  if q.1 then rowArchitectureEdge net e j (Or.inr hj) q.2
  else rowArchitectureEdge net e (net.source e) (Or.inl rfl) q.2

theorem sharedRowEdge_source (net : CompletePhysicalIncidence E B R) (e : E) (j : B)
    (hj : net.requester e = some j) (q : Bool × Fin 2) :
    net.source (sharedRowEdge net e j hj q) = if q.1 then j else net.source e := by
  unfold sharedRowEdge
  split_ifs <;> exact (rowArchitectureEdge_spec _ _ _ _ _).1

theorem sharedRowEdge_column (net : CompletePhysicalIncidence E B R) (e : E) (j : B)
    (hj : net.requester e = some j) (q : Bool × Fin 2) :
    net.column (sharedRowEdge net e j hj q) = q.2 := by
  unfold sharedRowEdge
  split_ifs <;> exact (rowArchitectureEdge_spec _ _ _ _ _).2.1

theorem sharedRowEdge_row (net : CompletePhysicalIncidence E B R) (e : E) (j : B)
    (hj : net.requester e = some j) (q : Bool × Fin 2) :
    net.row (sharedRowEdge net e j hj q) = net.row e := by
  unfold sharedRowEdge
  split_ifs <;> exact (rowArchitectureEdge_spec _ _ _ _ _).2.2

theorem sharedRowEdge_injective (net : CompletePhysicalIncidence E B R) (e : E) (j : B)
    (hj : net.requester e = some j) : Function.Injective (sharedRowEdge net e j hj) := by
  intro a b hab
  have hne : net.source e ≠ j := fun h => net.noLoop e (hj.trans (congrArg some h.symm))
  have hs := congrArg net.source hab
  simp only [sharedRowEdge_source] at hs
  have hfirst : a.1 = b.1 := by
    cases ha : a.1 <;> cases hb : b.1 <;> simp_all
  have hcol := congrArg net.column hab
  simp only [sharedRowEdge_column] at hcol
  exact Prod.ext hfirst hcol

theorem sharedRowEdge_covers (net : CompletePhysicalIncidence E B R) (e : E) (j : B)
    (hj : net.requester e = some j) (f : E) (hf : net.row f = net.row e) :
    ∃ q, sharedRowEdge net e j hj q = f := by
  by_cases hs : net.source f = net.source e
  · refine ⟨(false,net.column f), ?_⟩
    apply net.edge_ext _ _
    · simpa only [sharedRowEdge_source, Bool.false_eq_true, ite_false] using hs.symm
    · exact sharedRowEdge_column _ _ _ _ _
    · exact (sharedRowEdge_row _ _ _ _ _).trans hf.symm
  · have hjf : net.source f = j := Option.some.inj
      ((net.otherRequester e f hf.symm (Ne.symm hs)).symm.trans hj)
    refine ⟨(true,net.column f), ?_⟩
    apply net.edge_ext _ _
    · simpa only [sharedRowEdge_source, ite_true] using hjf.symm
    · exact sharedRowEdge_column _ _ _ _ _
    · exact (sharedRowEdge_row _ _ _ _ _).trans hf.symm

variable [Fintype E] [DecidableEq E] [DecidableEq R]

def physicalRowEdges (net : CompletePhysicalIncidence E B R) (r : R) : Finset E :=
  Finset.univ.filter (fun e => net.row e = r)

theorem physicalRowEdges_shared (net : CompletePhysicalIncidence E B R) (e : E) (j : B)
    (hj : net.requester e = some j) :
    physicalRowEdges net (net.row e) = Finset.univ.image (sharedRowEdge net e j hj) := by
  ext f
  constructor
  · intro hf
    obtain ⟨q,hq⟩ := sharedRowEdge_covers net e j hj f (Finset.mem_filter.mp hf).2
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hq⟩
  · intro hf
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sharedRowEdge_row net e j hj q⟩

theorem physicalRowEdges_shared_card (net : CompletePhysicalIncidence E B R) (e : E) (j : B)
    (hj : net.requester e = some j) : (physicalRowEdges net (net.row e)).card = 4 := by
  rw [physicalRowEdges_shared net e j hj, Finset.card_image_of_injective _ (sharedRowEdge_injective net e j hj)]
  norm_num

end PoissonReserve.R019
