module

public import PoissonReserve.RedirectionRequirements

/-! The marked bank comparison for every compatible inclusion of R_h. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

omit [Fintype E] [Fintype R] [Fintype V] [DecidableEq E] [DecidableEq B] in
theorem physical_repair_coefficient_factor (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (e : E) (hu : physicalCanonical net θ.1 e) (h : ℝ) :
    evaluateRowCoefficients (repairRequirementCoefficients (physicalRescueRequirement net θ e)
      (markedRowBank net emb θ σ (net.row e)) (θ.2.2 (net.row e)) (net.label e))
      (physicalRowRate net.toPhysicalIncidence h (net.row e))
      (physicalRowRate net.toPhysicalIncidence h (net.row e)) =
      physicalRepairMajorant net θ 1 h e *
        realIndicator (requirementBankAtom (physicalRescueRequirement net θ e)
          (physicalRequirementHit net emb θ σ e)) := by
  classical
  unfold physicalRepairMajorant
  cases hreq : physicalRescueRequirement net θ e with
  | impossible => simp [repairRequirementCoefficients,evaluateRowCoefficients,repairRequirementMajorant]
  | retained => simp [repairRequirementCoefficients,evaluateRowCoefficients,repairRequirementMajorant,
      requirementBankAtom,realIndicator]
  | ordinary p =>
      have hb := physicalRequirement_ordinary_bank net emb θ σ e p hu hreq
      unfold repairRequirementCoefficients
      rw [hb]
      by_cases hh : bankPartner σ (emb.rowVertex (net.row e)) =
        emb.columnVertex (physicalRequirementKey net θ e)
      all_goals
        by_cases hc : θ.2.2 (net.row e) = net.label e <;>
          simp [hh,hc,physicalRequirementHit,evaluateRowCoefficients,repairRequirementMajorant,
            requirementBankAtom,realIndicator]
  | trigger => simp [repairRequirementCoefficients,evaluateRowCoefficients,repairRequirementMajorant]

omit [Fintype V] [DecidableEq B] in
theorem redirectionMarginalConditional_factor (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (h : ℝ) (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    redirectionMarginalConditional net emb θ σ h S =
      ∏ e ∈ S, evaluateRowCoefficients
        (repairRequirementCoefficients (physicalRescueRequirement net θ e)
          (markedRowBank net emb θ σ (net.row e)) (θ.2.2 (net.row e)) (net.label e))
        (physicalRowRate net.toPhysicalIncidence h (net.row e))
        (physicalRowRate net.toPhysicalIncidence h (net.row e)) := by
  classical
  let acc : E → Bool → Prop := fun e a =>
    rescueRowOutput (markedRedirectionRowPlan net emb θ σ (net.row e)) a = some (net.label e)
  have hh : ∀ a, S ⊆ markedRedirectionOutput net emb θ σ a ↔
      S ⊆ coordinateOutput net.row acc a := by
    intro a
    constructor
    · intro hh e he
      have hm := (markedRedirection_mem_iff net emb θ σ a e).1 (hh he)
      simpa only [coordinateOutput,Finset.mem_filter,Finset.mem_univ,true_and,
        acc,markedRedirectionRowLabels] using hm.2
    · intro hh e he
      apply (markedRedirection_mem_iff net emb θ σ a e).2
      refine ⟨hu e he, ?_⟩
      simpa only [coordinateOutput,Finset.mem_filter,Finset.mem_univ,true_and,
        acc,markedRedirectionRowLabels] using hh he
  have heq : redirectionMarginalConditional net emb θ σ h S =
      inclusionMass (productChoiceWeight (fun r => binaryClockWeight (physicalRowRate net.toPhysicalIncidence h r)))
        (coordinateOutput net.row acc) S := by
    unfold redirectionMarginalConditional inclusionMass clockBinaryWeight
    apply Finset.sum_congr rfl
    intro a _
    simp only [hh a]
  rw [heq,coordinate_inclusion]
  · apply Finset.prod_congr rfl
    intro e _
    exact repairRequirement_probability _ _ _ _ _ _ _
  · intro e he f hf hef
    exact congrArg Subtype.val (compatible_row_injective net.toPhysicalIncidence S hS
      (show net.row (⟨e,he⟩ : S).val = net.row (⟨f,hf⟩ : S).val from hef))
  · intro r
    simp [binaryClockWeight]

omit [Fintype V] [DecidableEq B] in
theorem redirectionMarginalConditional_requirements (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (h : ℝ) (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    redirectionMarginalConditional net emb θ σ h S =
      (∏ e ∈ S, physicalRepairMajorant net θ 1 h e) *
        realIndicator (physicalRequirementEvent net emb θ S hS hu σ) := by
  rw [redirectionMarginalConditional_factor net emb θ σ h S hS hu]
  calc
    _ = ∏ e ∈ S, (physicalRepairMajorant net θ 1 h e *
        realIndicator (requirementBankAtom (physicalRescueRequirement net θ e)
          (physicalRequirementHit net emb θ σ e))) := by
      apply Finset.prod_congr rfl
      intro e he
      exact physical_repair_coefficient_factor net emb θ σ e (hu e he) h
    _ = _ := by
      rw [Finset.prod_mul_distrib,realIndicator_prod,
        physical_requirement_atoms_iff net emb θ σ S hS hu]

omit [DecidableEq B] in
theorem redirectionMarginalConditional_bank_factor (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (h : ℝ) (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    (∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
      redirectionMarginalConditional net emb θ σ h S) =
      (∏ e ∈ S, physicalRepairMajorant net θ 1 h e) *
        markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ
          (physicalRequirementEvent net emb θ S hS hu) := by
  classical
  simp_rw [redirectionMarginalConditional_requirements net emb θ _ h S hS hu]
  unfold markedBankEventMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hh : physicalRequirementEvent net emb θ S hS hu σ
  · simp only [realIndicator,ite_eq_left hh,mul_one]
    ring
  · simp [hh,realIndicator]

theorem redirectionMarginalConditional_bank_bound [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e)
    (n j : ℕ) (hV : Fintype.card V=2*n) (hn : 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) (hSj : S.card ≤ j)
    (h : ℝ) (h0 : 0 ≤ h) :
    (∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
      redirectionMarginalConditional net emb θ σ h S) ≤
      ∏ e ∈ S, physicalRepairMajorant net θ (repairSurvival (2*(n : ℝ)-1) j) h e := by
  classical
  rw [redirectionMarginalConditional_bank_factor net emb θ h S hS hu]
  by_cases ht : ∃ e ∈ S, physicalRescueRequirement net θ e = .trigger
  · obtain ⟨e,he,hreq⟩ := ht
    have hz : ∀ q, (∏ e ∈ S, physicalRepairMajorant net θ q h e) = 0 := by
      intro q
      exact Finset.prod_eq_zero he (by simp [physicalRepairMajorant,hreq,repairRequirementMajorant])
    rw [hz 1,hz _,zero_mul]
  · have hF : (physicalTriggerSet net θ S).card = 0 := by
      rw [physicalTriggerSet_card]
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro e he hh
      exact ht ⟨e,he,hh⟩
    have hbank := physicalRequirement_survival_bound net emb θ S hS hu n j hV hn hj hjn hSj
    rw [hF,bankQ_zero,one_mul,physicalOrdinarySet_card] at hbank
    have hsafe : 0 ≤ ∏ e ∈ S, physicalRepairMajorant net θ 1 h e :=
      Finset.prod_nonneg (fun e _ => physicalRepairMajorant_nonneg net θ 1 h e (by norm_num) h0)
    rw [physicalRepairMajorant_product_factor net θ S (repairSurvival (2*(n : ℝ)-1) j) h]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbank hsafe

omit [Fintype E] [Fintype V] [DecidableEq B] in
theorem redirectionMarginalConditional_unrealized (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (h : ℝ) (S : Finset E) (e : E) (he : e ∈ S) (hu : ¬physicalCanonical net θ.1 e) :
    redirectionMarginalConditional net emb θ σ h S = 0 := by
  unfold redirectionMarginalConditional inclusionMass
  apply Finset.sum_eq_zero
  intro a _
  have hh : ¬ S ⊆ markedRedirectionOutput net emb θ σ a := by
    intro hh
    exact hu ((markedRedirection_mem_iff net emb θ σ a e).1 (hh he)).1
  simp only [ite_eq_right hh]

def markedRedirectionInclusion (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (h : ℝ) (S : Finset E) : ℝ :=
  inclusionMass (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) S

omit [Fintype E] in
theorem markedRedirectionInclusion_disintegrate (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (h : ℝ) (S : Finset E) :
    markedRedirectionInclusion net emb h S =
      ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        ∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
          redirectionMarginalConditional net emb θ σ h S := by
  unfold markedRedirectionInclusion inclusionMass markedRedirectionWeight markedJointWeight
    redirectionMarginalConditional inclusionMass markedRedirectionPathOutput
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro θ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp [mul_assoc]

theorem markedRedirectionInclusion_bank_bound [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (n j : ℕ) (hV : Fintype.card V=2*n) (hn : 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) (hSj : S.card ≤ j)
    (h : ℝ) (h0 : 0 ≤ h) :
    markedRedirectionInclusion net emb h S ≤
      ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        (if ∀ e ∈ S, physicalCanonical net θ.1 e then
          ∏ e ∈ S, physicalRepairMajorant net θ (repairSurvival (2*(n : ℝ)-1) j) h e else 0) := by
  classical
  rw [markedRedirectionInclusion_disintegrate]
  apply Finset.sum_le_sum
  intro θ _
  apply mul_le_mul_of_nonneg_left _ (markedAuxiliaryWeight_probability.1 θ)
  by_cases hu : ∀ e ∈ S, physicalCanonical net θ.1 e
  · rw [ite_eq_left hu]
    exact redirectionMarginalConditional_bank_bound net emb θ S hS hu n j hV hn hj hjn hSj h h0
  · rw [ite_eq_right hu]
    have hex : ∃ e ∈ S, ¬physicalCanonical net θ.1 e := by
      push Not at hu
      exact hu
    obtain ⟨e,he,hue⟩ := hex
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro σ _
    rw [redirectionMarginalConditional_unrealized net emb θ σ h S e he hue,mul_zero]

end PoissonReserve.R019
