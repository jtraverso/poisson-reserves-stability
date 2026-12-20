module

public import PoissonReserve.MarkedRescueLaw
public import PoissonReserve.PhysicalRestriction
public import PoissonReserve.RescueRequirements


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

def physicalCanonical (net : CompletePhysicalIncidence E B R) (u : B → InjectionState) (e : E) : Prop :=
  injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem canonicalEdge_of_realized (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (e : E) (he : physicalCanonical net u e) :
    canonicalEdge net u (net.source e) (columnBool (net.column e)) = e := by
  have hc : boolColumn (columnBool (net.column e)) = net.column e := by
    generalize net.column e = c
    fin_cases c <;> rfl
  have hs := canonicalEdge_spec net u (net.source e) (columnBool (net.column e))
  apply net.edge_ext _ _ hs.1 (hs.2.2.trans hc)
  apply (net.rowSlot (net.source e) _ _ (Or.inl hs.1) (Or.inl rfl)).mp
  rw [hs.2.1, hc]
  exact he

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem canonicalEdge_is_realized (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (b : B) (t : Bool) : physicalCanonical net u (canonicalEdge net u b t) := by
  have hs := canonicalEdge_spec net u b t
  simp only [physicalCanonical, hs.1, hs.2.2, hs.2.1]

omit [Fintype E] [Fintype R] [Fintype V] [DecidableEq B] in
theorem markedRescue_mem_iff (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (a : R → Bool) (e : E) :
    e ∈ markedRescueOutput net emb θ σ a ↔ physicalCanonical net θ.1 e ∧
      markedRowLabels net emb θ σ a (net.row e) = some (net.label e) := by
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

def markedConditionalInclusion (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (d t : ℝ) (S : Finset E) : ℝ :=
  inclusionMass (clockBinaryWeight (rescueActivationRate net d t))
    (markedRescueOutput net emb θ σ) S

omit [Fintype V] [DecidableEq B] in
theorem markedConditionalInclusion_factor (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (d t : ℝ) (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    markedConditionalInclusion net emb θ σ d t S =
      ∏ e ∈ S, evaluateRowCoefficients
        (requirementCoefficients
          (rescueRequirement (net.rowShared (net.row e)) (markedRowAvailable net θ.1 (net.row e))
            (markedRowOpened net θ (net.row e)) (θ.2.2 (net.row e)) (net.label e))
          (markedRowBank net emb θ σ (net.row e)) (θ.2.2 (net.row e)) (net.label e))
        t (rescuePrivateClock d t) := by
  classical
  let acc : E → Bool → Prop := fun e a =>
    rescueRowOutput (markedRowPlan net emb θ σ (net.row e)) a = some (net.label e)
  have hh : ∀ a, S ⊆ markedRescueOutput net emb θ σ a ↔
      S ⊆ coordinateOutput net.row acc a := by
    intro a
    constructor
    · intro hh e he
      have hm := (markedRescue_mem_iff net emb θ σ a e).1 (hh he)
      simpa only [coordinateOutput, Finset.mem_filter, Finset.mem_univ, true_and,
        acc, markedRowLabels] using hm.2
    · intro hh e he
      apply (markedRescue_mem_iff net emb θ σ a e).2
      refine ⟨hu e he, ?_⟩
      simpa only [coordinateOutput, Finset.mem_filter, Finset.mem_univ, true_and,
        acc, markedRowLabels] using hh he
  have heq : markedConditionalInclusion net emb θ σ d t S =
      inclusionMass (productChoiceWeight (fun r => binaryClockWeight (rescueActivationRate net d t r)))
        (coordinateOutput net.row acc) S := by
    unfold markedConditionalInclusion inclusionMass clockBinaryWeight
    apply Finset.sum_congr rfl
    intro a _
    simp only [hh a]
  rw [heq, coordinate_inclusion]
  · apply Finset.prod_congr rfl
    intro e _
    exact rescueRequirement_probability _ _ _ _ _ _ t (rescuePrivateClock d t)
      (markedRowBank_compatible net emb θ σ (net.row e))
  · intro e he f hf hef
    exact congrArg Subtype.val (compatible_row_injective net.toPhysicalIncidence S hS
      (show net.row (⟨e,he⟩ : S).val = net.row (⟨f,hf⟩ : S).val from hef))
  · intro r
    simp [binaryClockWeight]

def markedInclusion (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d t : ℝ) (S : Finset E) : ℝ :=
  inclusionMass (markedPathWeight net emb d t) (markedPathOutput net emb) S

omit [Fintype E] in
theorem markedInclusion_disintegrate (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d t : ℝ) (S : Finset E) :
    markedInclusion net emb d t S =
      ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        ∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
          markedConditionalInclusion net emb θ σ d t S := by
  unfold markedInclusion inclusionMass markedPathWeight markedJointWeight
    markedConditionalInclusion inclusionMass markedPathOutput
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro θ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp [mul_assoc]

omit [Fintype E] [Fintype V] [DecidableEq B] in
theorem markedConditionalInclusion_unrealized (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (d t : ℝ) (S : Finset E) (e : E) (he : e ∈ S) (hu : ¬physicalCanonical net θ.1 e) :
    markedConditionalInclusion net emb θ σ d t S = 0 := by
  unfold markedConditionalInclusion inclusionMass
  apply Finset.sum_eq_zero
  intro a _
  have hh : ¬ S ⊆ markedRescueOutput net emb θ σ a := by
    intro h
    exact hu ((markedRescue_mem_iff net emb θ σ a e).1 (h he)).1
  simp only [ite_eq_right hh]

end PoissonReserve.R019
