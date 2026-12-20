module

public import PoissonReserve.MarkedRequirementBank

/-! The mixed bank bound instantiated for the actual physical rescue sampler. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

def physicalRequirementEvent (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) (σ : BankState V) : Prop :=
  bankMatches (physicalRequirementEndpoints net emb θ S hS hu) (physicalTriggerSet net θ S) σ ∧
    bankAvoids (physicalRequirementEndpoints net emb θ S hS hu) (physicalOrdinarySet net θ S) σ

omit [Fintype E] [Fintype R] [DecidableEq B] in
theorem physicalRequirement_count_le (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (S : Finset E) :
    (physicalTriggerSet net θ S).card + (physicalOrdinarySet net θ S).card ≤ S.card := by
  have h := Finset.card_le_univ (physicalTriggerSet net θ S ∪ physicalOrdinarySet net θ S)
  rw [Finset.card_union_of_disjoint (physicalTrigger_ordinary_disjoint net θ S)] at h
  simpa using h

omit [Fintype E] [Fintype R] in
theorem physicalRequirement_mass_domination (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ
      (physicalRequirementEvent net emb θ S hS hu) ≤
      bankMass (physicalRequirementEvent net emb θ S hS hu) := by
  apply marked_bank_requirement_mass_domination (markedOwnedColumnData net emb θ)
    (physicalRequirementEndpoints net emb θ S hS hu) (physicalTriggerSet net θ S)
    (physicalOrdinarySet net θ S) (fun e => physicalRequirementKey net θ e.val)
  · intro e _
    rfl
  · intro e _ j t
    exact emb.disjoint (net.row e.val) j t
  · intro e he
    exact physicalRequirementKey_trigger_empty net θ e.val (Finset.mem_filter.mp he).2
  · intro e he
    obtain ⟨p,hp⟩ := (Finset.mem_filter.mp he).2
    exact physicalRequirementKey_ordinary_not_occupied net θ e.val p hp (hu e.val e.property)
  · intro e he i t ht
    obtain ⟨p,hp⟩ := (Finset.mem_filter.mp he).2
    change emb.rowVertex (net.row e.val) ≠ emb.rowVertex (net.row (canonicalEdge net θ.1 i t))
    intro hh
    exact physical_ordinary_row_not_owned net θ e.val p hp i t ht
      (emb.rowVertex.injective hh).symm

omit [Fintype E] [Fintype R] in
theorem physicalRequirement_mixed_bound [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ
      (physicalRequirementEvent net emb θ S hS hu) ≤
      bankQ ((Fintype.card V : ℝ)-1) (physicalTriggerSet net θ S).card *
        bankAvoidance ((Fintype.card V : ℝ)-1-2*((physicalTriggerSet net θ S).card : ℝ))
          (physicalOrdinarySet net θ S).card := by
  apply (physicalRequirement_mass_domination net emb θ S hS hu).trans_eq
  exact concrete_bank_mixed_avoidance (physicalRequirementEndpoints net emb θ S hS hu)
    (physicalTriggerSet net θ S) (physicalOrdinarySet net θ S)
    (physicalTrigger_ordinary_disjoint net θ S)

omit [Fintype E] [Fintype R] in
theorem physicalRequirement_survival_bound [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e)
    (n j : ℕ) (hV : Fintype.card V = 2*n) (hn : 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) (hSj : S.card ≤ j) :
    markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ
      (physicalRequirementEvent net emb θ S hS hu) ≤
      bankQ (2*(n : ℝ)-1) (physicalTriggerSet net θ S).card *
        repairSurvival (2*(n : ℝ)-1) j ^ (physicalOrdinarySet net θ S).card := by
  have hVreal : (Fintype.card V : ℝ) = 2*(n : ℝ) := by exact_mod_cast hV
  have hcount := physicalRequirement_count_le net θ S
  have hq : 0 ≤ bankQ (2*(n : ℝ)-1) (physicalTriggerSet net θ S).card := by
    rw [bankQ, ← hVreal, ← concrete_uniformBank_inclusions
      (physicalRequirementEndpoints net emb θ S hS hu) (physicalTriggerSet net θ S)]
    exact bankMass_nonneg _
  have h := physicalRequirement_mixed_bound net emb θ S hS hu
  rw [hVreal] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hq
  exact bankAvoidance_residual_le_survival_pow n (physicalTriggerSet net θ S).card j
    (physicalOrdinarySet net θ S).card hn hj hjn (by omega) (by omega)

end PoissonReserve.R019
