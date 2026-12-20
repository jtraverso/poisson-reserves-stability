module

public import PoissonReserve.PhysicalRequirementBank
public import PoissonReserve.RequirementBankPolynomial

/-! Exact conditional clock factorization and the concrete marked-bank polynomial bound. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def requirementBankAtom (req : RescueRequirement) (hit : Prop) : Prop :=
  match req with
  | .trigger => hit
  | .ordinary _ => ¬hit
  | _ => True

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

def physicalRequirementHit (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V) (e : E) : Prop :=
  bankPartner σ (emb.rowVertex (net.row e)) = emb.columnVertex (physicalRequirementKey net θ e)

omit [Fintype E] [Fintype R] [Fintype V] [DecidableEq E] [DecidableEq B] in
theorem physical_requirement_coefficient_factor (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (e : E) (hu : physicalCanonical net θ.1 e) (t r : ℝ) :
    evaluateRowCoefficients (requirementCoefficients (physicalRescueRequirement net θ e)
      (markedRowBank net emb θ σ (net.row e)) (θ.2.2 (net.row e)) (net.label e)) t r =
      requirementMajorant (physicalRescueRequirement net θ e) 1 t r *
        realIndicator (requirementBankAtom (physicalRescueRequirement net θ e)
          (physicalRequirementHit net emb θ σ e)) := by
  classical
  cases hreq : physicalRescueRequirement net θ e with
  | impossible => simp [requirementCoefficients,evaluateRowCoefficients,requirementMajorant]
  | retained => simp [requirementCoefficients,evaluateRowCoefficients,requirementMajorant,
      requirementBankAtom,realIndicator]
  | ordinary p =>
      have hb := physicalRequirement_ordinary_bank net emb θ σ e p hu hreq
      unfold requirementCoefficients
      rw [hb]
      by_cases hh : bankPartner σ (emb.rowVertex (net.row e)) =
        emb.columnVertex (physicalRequirementKey net θ e) <;> cases p <;>
        simp [hh,physicalRequirementHit,evaluateRowCoefficients,requirementMajorant,requirementBankAtom,realIndicator]
  | trigger =>
      have hb := physicalRequirement_trigger_bank net emb θ σ e hreq
      unfold requirementCoefficients
      rw [hb]
      by_cases hh : bankPartner σ (emb.rowVertex (net.row e)) =
        emb.columnVertex (physicalRequirementKey net θ e) <;>
        simp [hh,physicalRequirementHit,evaluateRowCoefficients,requirementMajorant,requirementBankAtom,realIndicator]

omit [Fintype E] [Fintype R] [Fintype V] [DecidableEq B] [DecidableEq V] in
theorem physical_requirement_atoms_iff (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    (∀ e ∈ S, requirementBankAtom (physicalRescueRequirement net θ e)
      (physicalRequirementHit net emb θ σ e)) ↔ physicalRequirementEvent net emb θ S hS hu σ := by
  constructor
  · intro h
    constructor
    · intro e he
      have ht := (Finset.mem_filter.mp he).2
      have hh := h e.val e.property
      rw [ht] at hh
      exact hh
    · intro e he
      obtain ⟨p,hp⟩ := (Finset.mem_filter.mp he).2
      have hh := h e.val e.property
      rw [hp] at hh
      exact hh
  · intro h e he
    cases hreq : physicalRescueRequirement net θ e with
    | impossible => trivial
    | retained => trivial
    | ordinary p =>
        apply h.2 ⟨e,he⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨p,hreq⟩⟩
    | trigger =>
        apply h.1 ⟨e,he⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hreq⟩

omit [Fintype V] [DecidableEq B] in
theorem markedConditionalInclusion_requirements (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (d t : ℝ) (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    markedConditionalInclusion net emb θ σ d t S =
      (∏ e ∈ S, requirementMajorant (physicalRescueRequirement net θ e) 1 t (rescuePrivateClock d t)) *
        realIndicator (physicalRequirementEvent net emb θ S hS hu σ) := by
  rw [markedConditionalInclusion_factor net emb θ σ d t S hS hu]
  calc
    _ = ∏ e ∈ S, (requirementMajorant (physicalRescueRequirement net θ e) 1 t (rescuePrivateClock d t) *
        realIndicator (requirementBankAtom (physicalRescueRequirement net θ e)
          (physicalRequirementHit net emb θ σ e))) := by
      apply Finset.prod_congr rfl
      intro e he
      exact physical_requirement_coefficient_factor net emb θ σ e (hu e he) t (rescuePrivateClock d t)
    _ = _ := by
      rw [Finset.prod_mul_distrib,realIndicator_prod,
        physical_requirement_atoms_iff net emb θ σ S hS hu]

omit [DecidableEq B] in
theorem markedConditionalInclusion_bank_factor (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (d t : ℝ) (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    (∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
      markedConditionalInclusion net emb θ σ d t S) =
      (∏ e ∈ S, requirementMajorant (physicalRescueRequirement net θ e) 1 t (rescuePrivateClock d t)) *
        markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ
          (physicalRequirementEvent net emb θ S hS hu) := by
  classical
  simp_rw [markedConditionalInclusion_requirements net emb θ _ d t S hS hu]
  unfold markedBankEventMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hh : physicalRequirementEvent net emb θ S hS hu σ
  · simp only [realIndicator,ite_eq_left hh,mul_one]
    ring
  · simp [hh,realIndicator]

theorem filter_subtype_card {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    ((Finset.univ : Finset S).filter (fun e => P e.val)).card = (S.filter P).card := by
  classical
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    exact Finset.mem_filter.mpr ⟨e.property,(Finset.mem_filter.mp he).2⟩
  · intro e _ f _ hef
    exact Subtype.ext hef
  · intro e he
    exact ⟨⟨e,(Finset.mem_filter.mp he).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩,rfl⟩

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalTriggerSet_card (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (S : Finset E) :
    (physicalTriggerSet net θ S).card = (S.filter (fun e => physicalRescueRequirement net θ e=.trigger)).card :=
  filter_subtype_card S (fun e => physicalRescueRequirement net θ e=.trigger)

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq B] in
theorem physicalOrdinarySet_card (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (S : Finset E) :
    (physicalOrdinarySet net θ S).card =
      (S.filter (fun e => ∃ p, physicalRescueRequirement net θ e=.ordinary p)).card :=
  filter_subtype_card S (fun e => ∃ p, physicalRescueRequirement net θ e=.ordinary p)

theorem markedConditionalInclusion_bank_bound [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e)
    (n j : ℕ) (hV : Fintype.card V=2*n) (hn : 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) (hSj : S.card ≤ j)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
      markedConditionalInclusion net emb θ σ (2*(n : ℝ)-1) t S) ≤
      requirementBankPolynomial (bankQ (2*(n : ℝ)-1)) (repairSurvival (2*(n : ℝ)-1) j)
        t (rescuePrivateClock (2*(n : ℝ)-1) t) (physicalRescueRequirement net θ) S := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 5 ≤ 2*(n : ℝ)-1 := by linarith
  have hr := (rescuePrivateClock_bounds (2*(n : ℝ)-1) t hd ht ht1).1
  have hsafe : 0 ≤ ∏ e ∈ S, requirementMajorant (physicalRescueRequirement net θ e) 1 t
      (rescuePrivateClock (2*(n : ℝ)-1) t) :=
    Finset.prod_nonneg (fun e _ => requirementMajorant_nonneg _ _ _ _ (by norm_num) ht hr)
  have hbank := physicalRequirement_survival_bound net emb θ S hS hu n j hV hn hj hjn hSj
  rw [markedConditionalInclusion_bank_factor net emb θ _ t S hS hu]
  have h := mul_le_mul_of_nonneg_left hbank hsafe
  rw [physicalTriggerSet_card, physicalOrdinarySet_card] at h
  unfold requirementBankPolynomial
  rw [requirementMajorant_product_factor (physicalRescueRequirement net θ) S
    (repairSurvival (2*(n : ℝ)-1) j) t (rescuePrivateClock (2*(n : ℝ)-1) t)]
  convert h using 1
  ring

end PoissonReserve.R019
