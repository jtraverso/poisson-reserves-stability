module

public import PoissonReserve.Paper1.TwoBlockExactAverage
public import PoissonReserve.Paper1.TwoBlockExactPhysical
public import PoissonReserve.MarkedInclusionBankPolynomial
public import PoissonReserve.RedirectionRequirementBank

@[expose] public section

/-!
# Exact pair inclusions as auxiliary averages

For `|V| = 8` the bank functional `z^m ↦ π_m(7)` on polynomials of degree at most four is the
quadrature `Lz` with nodes `0, 1/4, 1/2, 1`. The exact bank identity turns the conditional bank
mass of a support of at most two edges into `Lz` of a product of per-edge factors
`Phi - z² Psi · [block occupied]` (`mass_nodes`). The occupancy of a block is the sum over the
edges of the opposite column (the pins) of the retained indicator (`occ_pins`). Expanding gives
the exact pair inclusion as finitely many `exactAv` terms (`pair_diff_expand`,
`pair_same_expand`), for any per-edge majorant; both marked laws have this form.
-/

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

set_option linter.unusedSectionVars false

/-- The bank functional for `d = 7` on polynomials of degree at most four. -/
def Lz (Φ : ℝ → ℝ) : ℝ := 34/105 * Φ 0 + 256/315 * Φ (1/4) - 16/105 * Φ (1/2) + 1/63 * Φ 1

theorem Lz_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (Φ : ι → ℝ → ℝ) :
    (∑ i ∈ s, c i * Lz (Φ i)) = Lz (fun z => ∑ i ∈ s, c i * Φ i z) := by
  unfold Lz
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro i _; ring
    · apply Finset.sum_congr rfl; intro i _; ring
  · apply Finset.sum_congr rfl; intro i _; ring

theorem Lz_const_mul (c : ℝ) (Φ : ℝ → ℝ) : c * Lz Φ = Lz (fun z => c * Φ z) := by
  unfold Lz; ring

theorem Lz_congr {Φ Ψ : ℝ → ℝ} (h : ∀ z, Φ z = Ψ z) : Lz Φ = Lz Ψ := by
  unfold Lz; simp only [h]

theorem beta_nodes (a k : ℕ) (hak : a + k ≤ 4) :
    bankQ 7 a * bankAvoidance (7 - 2 * (a : ℝ)) k = Lz (fun z => z ^ a * (1 - z) ^ k) := by
  have ha : a ≤ 4 := by omega
  have hk : k ≤ 4 := by omega
  interval_cases a <;> interval_cases k <;>
    first | omega | norm_num [bankQ, bankDenominator, bankAvoidance, Lz, Finset.prod_range_succ]

theorem powerset_signed_sum {ι : Type*} [DecidableEq ι] (P : Finset ι) (a o : ℕ) (hPo : P.card ≤ o)
    (z : ℝ) :
    (∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * (z ^ (a + 2 * U.card) * (1 - z) ^ (o - U.card))) =
      z ^ a * (1 - z) ^ (o - P.card) * (1 - z - z ^ 2) ^ P.card := by
  have hprod : (1 - z - z ^ 2) ^ P.card = ∏ _i ∈ P, ((-z ^ 2) + (1 - z)) := by
    rw [Finset.prod_const]; ring
  rw [hprod, Finset.prod_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  have hUP := Finset.mem_powerset.mp hU
  have hc := Finset.card_le_card hUP
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hUP]
  have ho : o - U.card = (o - P.card) + (P.card - U.card) := by omega
  rw [ho, pow_add, pow_add, neg_pow, pow_mul]
  ring

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

/-- The bank weight of an edge before occupancy: triggers `z`, ordinary births `1 - z`. -/
def kap0 (z : ℝ) : RescueRequirement → ℝ
  | .trigger => z
  | .ordinary _ => 1 - z
  | _ => 1

/-- Majorant times the bank weight. -/
def Phi (f : RescueRequirement → Bool → ℝ) (z : ℝ) (r : RescueRequirement) (fl : Bool) : ℝ :=
  f r fl * kap0 z r

/-- The ordinary part of a majorant. -/
def Psi (f : RescueRequirement → Bool → ℝ) (r : RescueRequirement) (fl : Bool) : ℝ :=
  match r with
  | .ordinary _ => f r fl
  | _ => 0

/-- The retained indicator. -/
def Ret (r : RescueRequirement) (_fl : Bool) : ℝ :=
  match r with
  | .retained => 1
  | _ => 0

/-- The edges of the same block in the opposite column. -/
def pinSet (net : CompletePhysicalIncidence E B R) (e : E) : Finset E :=
  Finset.univ.filter (fun g => net.source g = net.source e ∧ net.column g ≠ net.column e)

theorem physicalOccOrd_card (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (S : Finset E) :
    (physicalOccOrd net θ S).card = (S.filter (fun e =>
      (∃ p, physicalRescueRequirement net θ e = .ordinary p) ∧
        markedOccupied net θ (net.source e) ≠ ∅)).card := by
  classical
  unfold physicalOccOrd physicalOrdinarySet
  rw [Finset.filter_filter]
  have h := filter_subtype_card S (fun e => (∃ p, physicalRescueRequirement net θ e = .ordinary p) ∧
    markedOccupied net θ (physicalRequirementKey net θ e).1 ≠ ∅)
  rw [h]
  congr 1
  apply Finset.filter_congr
  intro e _
  constructor
  · rintro ⟨⟨p, hp⟩, ho⟩
    have ht : physicalRescueRequirement net θ e ≠ .trigger := by rw [hp]; exact fun h => by cases h
    rw [physicalRequirementKey_nontrigger net θ e ht] at ho
    exact ⟨⟨p, hp⟩, ho⟩
  · rintro ⟨⟨p, hp⟩, ho⟩
    have ht : physicalRescueRequirement net θ e ≠ .trigger := by rw [hp]; exact fun h => by cases h
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [physicalRequirementKey_nontrigger net θ e ht]
    exact ho

/-- The product of the bank weights of the edges of a support. -/
theorem kappa_product (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (S : Finset E) (z : ℝ) :
    (∏ e ∈ S, (kap0 z (physicalRescueRequirement net θ e) -
      z ^ 2 * (match physicalRescueRequirement net θ e with | .ordinary _ => 1 | _ => 0) *
        realIndicator (markedOccupied net θ (net.source e) ≠ ∅))) =
      z ^ (S.filter (fun e => physicalRescueRequirement net θ e = .trigger)).card *
        (1 - z) ^ ((S.filter (fun e => ∃ p, physicalRescueRequirement net θ e = .ordinary p)).card -
          (S.filter (fun e => (∃ p, physicalRescueRequirement net θ e = .ordinary p) ∧
            markedOccupied net θ (net.source e) ≠ ∅)).card) *
        (1 - z - z ^ 2) ^ (S.filter (fun e => (∃ p, physicalRescueRequirement net θ e = .ordinary p) ∧
            markedOccupied net θ (net.source e) ≠ ∅)).card := by
  classical
  have hpt : ∀ e, (kap0 z (physicalRescueRequirement net θ e) - z ^ 2 *
      (match physicalRescueRequirement net θ e with | .ordinary _ => 1 | _ => 0) *
      realIndicator (markedOccupied net θ (net.source e) ≠ ∅)) =
      (if physicalRescueRequirement net θ e = .trigger then z else 1) *
      (if (∃ p, physicalRescueRequirement net θ e = .ordinary p) ∧
          markedOccupied net θ (net.source e) ≠ ∅ then 1 - z - z ^ 2 else 1) *
      (if (∃ p, physicalRescueRequirement net θ e = .ordinary p) ∧
          ¬markedOccupied net θ (net.source e) ≠ ∅ then 1 - z else 1) := by
    intro e
    cases h : physicalRescueRequirement net θ e with
    | impossible => simp [kap0]
    | retained => simp [kap0]
    | trigger => simp [kap0]
    | ordinary p =>
        have hx : ∃ q, RescueRequirement.ordinary p = .ordinary q := ⟨p, rfl⟩
        simp only [kap0, realIndicator, reduceCtorEq, if_false, hx, true_and]
        split_ifs <;> simp_all <;> ring
  erw [Finset.prod_congr rfl (fun e _ => hpt e)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun e => ∃ p, physicalRescueRequirement net θ e = .ordinary p))
    (fun e => markedOccupied net θ (net.source e) ≠ ∅)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have h4 : (S.filter (fun e => (∃ p, physicalRescueRequirement net θ e = .ordinary p) ∧
        ¬markedOccupied net θ (net.source e) ≠ ∅)).card =
      (S.filter (fun e => ∃ p, physicalRescueRequirement net θ e = .ordinary p)).card -
        (S.filter (fun e => (∃ p, physicalRescueRequirement net θ e = .ordinary p) ∧
          markedOccupied net θ (net.source e) ≠ ∅)).card := by omega
  rw [h4]
  ring

/-- The exact conditional bank mass of a support of at most two edges, through `Lz`. -/
theorem mass_nodes [Nonempty (BankState V)] (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 8) (θ : MarkedAuxiliary B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) (hS2 : S.card ≤ 2)
    (m : E → RescueRequirement → Bool → ℝ) :
    (∏ e ∈ S, reqVal net θ (m e) e) *
      markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ
        (physicalRequirementEvent net emb θ S hS hu) =
      Lz (fun z => ∏ e ∈ S, (reqVal net θ (Phi (m e) z) e -
        z ^ 2 * reqVal net θ (Psi (m e)) e *
          realIndicator (markedOccupied net θ (net.source e) ≠ ∅))) := by
  classical
  rw [physicalRequirement_exact_mass net emb θ S hS hu]
  have hV' : (Fintype.card V : ℝ) - 1 = 7 := by rw [hV]; norm_num
  rw [hV']
  set nF := (physicalTriggerSet net θ S).card with hnF
  set nO := (physicalOrdinarySet net θ S).card with hnO
  have hPO : (physicalOccOrd net θ S).card ≤ nO :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hFO : nF + nO ≤ 2 := by
    have hd := physicalTrigger_ordinary_disjoint net θ S
    have hc := Finset.card_union_of_disjoint hd
    have hle : (physicalTriggerSet net θ S ∪ physicalOrdinarySet net θ S).card ≤ S.card := by
      calc _ ≤ (Finset.univ : Finset S).card := Finset.card_le_univ _
        _ = S.card := by simp
    omega
  have hterm : ∀ U ∈ (physicalOccOrd net θ S).powerset,
      (-1 : ℝ) ^ U.card * (bankQ 7 (nF + 2 * U.card) *
        bankAvoidance (7 - 2 * ((nF + 2 * U.card : ℕ) : ℝ)) (nO - U.card)) =
      (-1 : ℝ) ^ U.card * Lz (fun z => z ^ (nF + 2 * U.card) * (1 - z) ^ (nO - U.card)) := by
    intro U hU
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hU)
    rw [beta_nodes _ _ (by omega)]
  rw [Finset.sum_congr rfl hterm, Lz_sum, Lz_const_mul]
  apply Lz_congr
  intro z
  rw [powerset_signed_sum _ nF nO hPO z]
  have hk := kappa_product net θ S z
  rw [hnF, hnO, physicalTriggerSet_card, physicalOrdinarySet_card, physicalOccOrd_card, ← hk,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  unfold reqVal Phi Psi
  cases physicalRescueRequirement net θ e <;> simp [kap0] <;> ring

theorem canonicalEdge_canonical (net : CompletePhysicalIncidence E B R) (u : B → InjectionState)
    (b : B) (t : Bool) : physicalCanonical net u (canonicalEdge net u b t) := by
  have h := canonicalEdge_spec net u b t
  unfold physicalCanonical
  rw [h.1, h.2.2, h.2.1]

theorem retained_iff (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R) (g : E)
    (hg : physicalCanonical net θ.1 g) :
    physicalRescueRequirement net θ g = .retained ↔
      θ.2.1 (net.source g) = true ∧ θ.2.2 (net.row g) = net.label g := by
  have ha := marked_own_available net θ.1 g hg
  have ho := marked_own_opened net θ g hg
  unfold physicalRescueRequirement rescueRequirement
  rw [ha, ho]
  by_cases hc : θ.2.2 (net.row g) = net.label g
  · cases hθ : θ.2.1 (net.source g) <;> simp [hc]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, hc, ite_false, and_false, iff_false]
    split_ifs <;> simp

/-- The occupancy of the block of an ordinary canonical edge is the retained indicator of its
pins. -/
theorem occ_pins (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R) (e : E)
    (he : physicalCanonical net θ.1 e) (p : Bool)
    (ho : physicalRescueRequirement net θ e = .ordinary p) :
    realIndicator (markedOccupied net θ (net.source e) ≠ ∅) =
      ∑ g ∈ pinSet net e, (if physicalCanonical net θ.1 g then reqVal net θ Ret g else 0) := by
  classical
  have hnot : columnBool (net.column e) ∉ markedOccupied net θ (net.source e) := by
    have h := physicalRequirementKey_ordinary_not_occupied net θ e p ho he
    have ht : physicalRescueRequirement net θ e ≠ .trigger := by rw [ho]; exact fun h => by cases h
    rwa [physicalRequirementKey_nontrigger net θ e ht] at h
  have hcs := canonicalEdge_spec net θ.1 (net.source e) (!columnBool (net.column e))
  have hcolne : net.column (canonicalEdge net θ.1 (net.source e) (!columnBool (net.column e))) ≠
      net.column e := by
    rw [hcs.2.2]
    intro h
    have h2 := congrArg columnBool h
    rw [columnBool_boolColumn] at h2
    revert h2
    cases columnBool (net.column e) <;> simp
  have hcpin : canonicalEdge net θ.1 (net.source e) (!columnBool (net.column e)) ∈ pinSet net e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.1, hcolne⟩
  have hcan := canonicalEdge_canonical net θ.1 (net.source e) (!columnBool (net.column e))
  rw [Finset.sum_eq_single (canonicalEdge net θ.1 (net.source e) (!columnBool (net.column e)))]
  · rw [if_pos hcan]
    unfold reqVal Ret
    have hiff : (!columnBool (net.column e)) ∈ markedOccupied net θ (net.source e) ↔
        physicalRescueRequirement net θ
          (canonicalEdge net θ.1 (net.source e) (!columnBool (net.column e))) = .retained := by
      rw [retained_iff net θ _ hcan, hcs.1]
      simp [markedOccupied]
    have hocc : markedOccupied net θ (net.source e) ≠ ∅ ↔
        (!columnBool (net.column e)) ∈ markedOccupied net θ (net.source e) := by
      constructor
      · intro hne
        obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        revert hs hnot
        generalize columnBool (net.column e) = t
        intro hnot hs
        have hst : s ≠ t := fun h => hnot (h ▸ hs)
        have : s = !t := by cases s <;> cases t <;> simp_all
        rwa [this] at hs
      · intro hm h
        rw [h] at hm
        simp at hm
    by_cases hr : physicalRescueRequirement net θ
        (canonicalEdge net θ.1 (net.source e) (!columnBool (net.column e))) = .retained
    · rw [hr]
      simp [realIndicator, hocc.mpr (hiff.mpr hr)]
    · have hn : ¬ markedOccupied net θ (net.source e) ≠ ∅ := fun h => hr (hiff.mp (hocc.mp h))
      simp only [realIndicator, hn, ite_false]
  · intro g hg hgc
    by_cases hgcan : physicalCanonical net θ.1 g
    · exfalso
      apply hgc
      have hg' := (Finset.mem_filter.mp hg).2
      have h1 := canonicalEdge_of_realized net θ.1 g hgcan
      rw [hg'.1] at h1
      have h2 : columnBool (net.column g) = !columnBool (net.column e) := by
        have hne := hg'.2
        unfold columnBool
        revert hne
        generalize net.column g = a
        generalize net.column e = a'
        intro hne
        fin_cases a <;> fin_cases a' <;> simp_all
      rw [h2] at h1
      exact h1.symm
    · simp [hgcan]
  · intro h; exact (h hcpin).elim


/-- The integrand of the exact inclusion of `S` at the auxiliary `θ`. -/
def lawIntegrand (net : CompletePhysicalIncidence E B R) (m : E → RescueRequirement → Bool → ℝ)
    (S : Finset E) (θ : MarkedAuxiliary B R) (z : ℝ) : ℝ :=
  ∏ e ∈ S, (reqVal net θ (Phi (m e) z) e - z ^ 2 * reqVal net θ (Psi (m e)) e *
    realIndicator (markedOccupied net θ (net.source e) ≠ ∅))

/-- The rescue majorant. -/
def mRes (t : ℝ) (r : RescueRequirement) (_fl : Bool) : ℝ :=
  requirementMajorant r 1 t (rescuePrivateClock 7 t)

/-- The redirection majorant at row rate `rate`. -/
def mRed (rate : ℝ) (r : RescueRequirement) (fl : Bool) : ℝ :=
  match r with
  | .retained => 1
  | .ordinary _ => if fl then 1 else rate
  | _ => 0

theorem rescue_inclusion_exact [Nonempty (BankState V)] (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 8) (t : ℝ) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (hS2 : S.card ≤ 2) :
    markedInclusion net emb 7 t S =
      Lz (fun z => ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        (if ∀ e ∈ S, physicalCanonical net θ.1 e then
          lawIntegrand net (fun _ => mRes t) S θ z else 0)) := by
  classical
  rw [markedInclusion_disintegrate]
  have hθ : ∀ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
        markedConditionalInclusion net emb θ σ 7 t S) =
      markedAuxiliaryWeight θ * Lz (fun z => if ∀ e ∈ S, physicalCanonical net θ.1 e then
          lawIntegrand net (fun _ => mRes t) S θ z else 0) := by
    intro θ
    congr 1
    by_cases hu : ∀ e ∈ S, physicalCanonical net θ.1 e
    · rw [markedConditionalInclusion_bank_factor net emb θ 7 t S hS hu]
      have h := mass_nodes net emb hV θ S hS hu hS2 (fun _ => mRes t)
      simp only [if_pos hu]
      exact h
    · simp only [if_neg hu]
      obtain ⟨e, he, hne⟩ : ∃ e ∈ S, ¬ physicalCanonical net θ.1 e := by
        push Not at hu; exact hu
      rw [Finset.sum_eq_zero (fun σ _ => by
        rw [markedConditionalInclusion_unrealized net emb θ σ 7 t S e he hne, mul_zero])]
      unfold Lz; ring
  rw [Finset.sum_congr rfl (fun θ _ => hθ θ), Lz_sum]

theorem physicalRepairMajorant_reqVal (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (h : ℝ) (e : E) :
    physicalRepairMajorant net θ 1 h e =
      reqVal net θ (mRed (physicalRowRate net.toPhysicalIncidence h (net.row e))) e := by
  unfold physicalRepairMajorant reqVal mRed
  cases physicalRescueRequirement net θ e <;>
    simp [repairRequirementMajorant]

theorem redirection_inclusion_exact [Nonempty (BankState V)] (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 8) (h : ℝ) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (hS2 : S.card ≤ 2) :
    markedRedirectionInclusion net emb h S =
      Lz (fun z => ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        (if ∀ e ∈ S, physicalCanonical net θ.1 e then
          lawIntegrand net (fun e => mRed (physicalRowRate net.toPhysicalIncidence h (net.row e)))
            S θ z else 0)) := by
  classical
  rw [markedRedirectionInclusion_disintegrate]
  have hθ : ∀ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
        redirectionMarginalConditional net emb θ σ h S) =
      markedAuxiliaryWeight θ * Lz (fun z => if ∀ e ∈ S, physicalCanonical net θ.1 e then
          lawIntegrand net (fun e => mRed (physicalRowRate net.toPhysicalIncidence h (net.row e)))
            S θ z else 0) := by
    intro θ
    congr 1
    by_cases hu : ∀ e ∈ S, physicalCanonical net θ.1 e
    · rw [redirectionMarginalConditional_bank_factor net emb θ h S hS hu]
      have hh := mass_nodes net emb hV θ S hS hu hS2
        (fun e => mRed (physicalRowRate net.toPhysicalIncidence h (net.row e)))
      simp only [if_pos hu]
      rw [Finset.prod_congr rfl (fun e _ => physicalRepairMajorant_reqVal net θ h e)]
      exact hh
    · simp only [if_neg hu]
      obtain ⟨e, he, hne⟩ : ∃ e ∈ S, ¬ physicalCanonical net θ.1 e := by
        push Not at hu; exact hu
      rw [Finset.sum_eq_zero (fun σ _ => by
        rw [redirectionMarginalConditional_unrealized net emb θ σ h S e he hne, mul_zero])]
      unfold Lz; ring
  rw [Finset.sum_congr rfl (fun θ _ => hθ θ), Lz_sum]

theorem psi_occ (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (f : RescueRequirement → Bool → ℝ) (x : E) (hx : physicalCanonical net θ.1 x) :
    reqVal net θ (Psi f) x * realIndicator (markedOccupied net θ (net.source x) ≠ ∅) =
      ∑ g ∈ pinSet net x, reqVal net θ (Psi f) x *
        (if physicalCanonical net θ.1 g then reqVal net θ Ret g else 0) := by
  rw [← Finset.mul_sum]
  cases h : physicalRescueRequirement net θ x with
  | ordinary p => rw [occ_pins net θ x hx p h]
  | _ => simp [reqVal, Psi, h]

theorem exactAv_pair (net : CompletePhysicalIncidence E B R) (x y : E) (hxy : x ≠ y)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, y} F = ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (if physicalCanonical net θ.1 x ∧ physicalCanonical net θ.1 y then
        reqVal net θ (F x) x * reqVal net θ (F y) y else 0) := by
  classical
  unfold exactAv
  apply Finset.sum_congr rfl
  intro θ _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Finset.prod_pair hxy]

theorem exactAv_triple (net : CompletePhysicalIncidence E B R) (x y g : E) (hxy : x ≠ y)
    (hxg : x ≠ g) (hyg : y ≠ g) (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, y, g} F = ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (if physicalCanonical net θ.1 x ∧ physicalCanonical net θ.1 y ∧ physicalCanonical net θ.1 g
        then reqVal net θ (F x) x * reqVal net θ (F y) y * reqVal net θ (F g) g else 0) := by
  classical
  unfold exactAv
  apply Finset.sum_congr rfl
  intro θ _
  have hn : x ∉ ({y, g} : Finset E) := by simp [hxy, hxg]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Finset.prod_insert hn, Finset.prod_pair hyg, mul_assoc]

theorem exactAv_quad (net : CompletePhysicalIncidence E B R) (x y g f : E) (hxy : x ≠ y)
    (hxg : x ≠ g) (hxf : x ≠ f) (hyg : y ≠ g) (hyf : y ≠ f) (hgf : g ≠ f)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net {x, y, g, f} F = ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (if physicalCanonical net θ.1 x ∧ physicalCanonical net θ.1 y ∧
          physicalCanonical net θ.1 g ∧ physicalCanonical net θ.1 f then
        reqVal net θ (F x) x * reqVal net θ (F y) y * reqVal net θ (F g) g * reqVal net θ (F f) f
        else 0) := by
  classical
  unfold exactAv
  apply Finset.sum_congr rfl
  intro θ _
  have hn : x ∉ ({y, g, f} : Finset E) := by simp [hxy, hxg, hxf]
  have hn' : y ∉ ({g, f} : Finset E) := by simp [hyg, hyf]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Finset.prod_insert hn, Finset.prod_insert hn', Finset.prod_pair hgf, mul_assoc]

theorem four_sum_comm {Θ ι κ : Type*} [Fintype Θ] (s : Finset ι) (t : Finset κ) (z : ℝ)
    (A : Θ → ℝ) (Bf : ι → Θ → ℝ) (Cf : κ → Θ → ℝ) (Df : ι → κ → Θ → ℝ) :
    (∑ θ, A θ) - z ^ 2 * ∑ g ∈ s, ∑ θ, Bf g θ - z ^ 2 * ∑ f ∈ t, ∑ θ, Cf f θ +
      z ^ 4 * ∑ g ∈ s, ∑ f ∈ t, ∑ θ, Df g f θ =
    ∑ θ, (A θ - z ^ 2 * ∑ g ∈ s, Bf g θ - z ^ 2 * ∑ f ∈ t, Cf f θ +
      z ^ 4 * ∑ g ∈ s, ∑ f ∈ t, Df g f θ) := by
  have hB : (∑ g ∈ s, ∑ θ, Bf g θ) = ∑ θ, ∑ g ∈ s, Bf g θ := Finset.sum_comm
  have hC : (∑ f ∈ t, ∑ θ, Cf f θ) = ∑ θ, ∑ f ∈ t, Cf f θ := Finset.sum_comm
  have hD : (∑ g ∈ s, ∑ f ∈ t, ∑ θ, Df g f θ) = ∑ θ, ∑ g ∈ s, ∑ f ∈ t, Df g f θ := by
    calc (∑ g ∈ s, ∑ f ∈ t, ∑ θ, Df g f θ) = ∑ g ∈ s, ∑ θ, ∑ f ∈ t, Df g f θ :=
          Finset.sum_congr rfl (fun g _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hB, hC, hD, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- Expansion of the exact inclusion of a pair in different blocks. -/
theorem pair_diff_expand (net : CompletePhysicalIncidence E B R)
    (m : E → RescueRequirement → Bool → ℝ) (x y : E) (hxy : x ≠ y)
    (hsrc : net.source x ≠ net.source y) (z : ℝ) :
    (∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (if ∀ e ∈ ({x, y} : Finset E), physicalCanonical net θ.1 e then
        lawIntegrand net m {x, y} θ z else 0)) =
      exactAv net {x, y} (fun e => Phi (m e) z)
      - z ^ 2 * ∑ g ∈ pinSet net x, exactAv net {x, y, g}
          (fun e => if e = x then Psi (m x) else if e = y then Phi (m y) z else Ret)
      - z ^ 2 * ∑ f ∈ pinSet net y, exactAv net {x, y, f}
          (fun e => if e = x then Phi (m x) z else if e = y then Psi (m y) else Ret)
      + z ^ 4 * ∑ g ∈ pinSet net x, ∑ f ∈ pinSet net y, exactAv net {x, y, g, f}
          (fun e => if e = x then Psi (m x) else if e = y then Psi (m y) else Ret) := by
  classical
  have hpx : ∀ g ∈ pinSet net x, g ≠ x ∧ g ≠ y := by
    intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    refine ⟨fun h => hg'.2 (by rw [h]), fun h => hsrc (by rw [← hg'.1, h])⟩
  have hpy : ∀ f ∈ pinSet net y, f ≠ x ∧ f ≠ y := by
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    refine ⟨fun h => hsrc (by rw [← h, hf'.1]), fun h => hf'.2 (by rw [h])⟩
  have hgf : ∀ g ∈ pinSet net x, ∀ f ∈ pinSet net y, g ≠ f := by
    intro g hg f hf h
    have hg' := (Finset.mem_filter.mp hg).2
    have hf' := (Finset.mem_filter.mp hf).2
    exact hsrc (by rw [← hg'.1, h, hf'.1])
  rw [exactAv_pair net x y hxy,
    Finset.sum_congr rfl (fun g hg => exactAv_triple net x y g hxy (hpx g hg).1.symm
      (hpx g hg).2.symm _),
    Finset.sum_congr rfl (fun f hf => exactAv_triple net x y f hxy (hpy f hf).1.symm
      (hpy f hf).2.symm _),
    Finset.sum_congr rfl (fun g hg => Finset.sum_congr rfl (fun f hf =>
      exactAv_quad net x y g f hxy (hpx g hg).1.symm (hpy f hf).1.symm (hpx g hg).2.symm
        (hpy f hf).2.symm (hgf g hg f hf) _)),
    four_sum_comm]
  apply Finset.sum_congr rfl
  intro θ _
  by_cases hc : physicalCanonical net θ.1 x ∧ physicalCanonical net θ.1 y
  · have hall : ∀ e ∈ ({x, y} : Finset E), physicalCanonical net θ.1 e := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hc.1
      · exact hc.2
    rw [if_pos hall, if_pos hc]
    unfold lawIntegrand
    rw [Finset.prod_pair hxy]
    have ex : z ^ 2 * reqVal net θ (Psi (m x)) x *
        realIndicator (markedOccupied net θ (net.source x) ≠ ∅) =
        z ^ 2 * ∑ g ∈ pinSet net x, reqVal net θ (Psi (m x)) x *
          (if physicalCanonical net θ.1 g then reqVal net θ Ret g else 0) := by
      rw [mul_assoc, psi_occ net θ _ x hc.1]
    have ey : z ^ 2 * reqVal net θ (Psi (m y)) y *
        realIndicator (markedOccupied net θ (net.source y) ≠ ∅) =
        z ^ 2 * ∑ f ∈ pinSet net y, reqVal net θ (Psi (m y)) y *
          (if physicalCanonical net θ.1 f then reqVal net θ Ret f else 0) := by
      rw [mul_assoc, psi_occ net θ _ y hc.2]
    rw [ex, ey]
    have t1 : ∀ g ∈ pinSet net x, markedAuxiliaryWeight θ *
        (if physicalCanonical net θ.1 x ∧ physicalCanonical net θ.1 y ∧ physicalCanonical net θ.1 g
          then reqVal net θ ((fun e => if e = x then Psi (m x) else if e = y then Phi (m y) z
            else Ret) x) x *
            reqVal net θ ((fun e => if e = x then Psi (m x) else if e = y then Phi (m y) z
              else Ret) y) y *
            reqVal net θ ((fun e => if e = x then Psi (m x) else if e = y then Phi (m y) z
              else Ret) g) g else 0) =
        markedAuxiliaryWeight θ * (reqVal net θ (Psi (m x)) x *
          (if physicalCanonical net θ.1 g then reqVal net θ Ret g else 0) *
            reqVal net θ (Phi (m y) z) y) := by
      intro g hg
      simp only [if_pos rfl, if_neg hxy.symm, if_neg (hpx g hg).1, if_neg (hpx g hg).2]
      by_cases hg' : physicalCanonical net θ.1 g
      · simp only [hc.1, hc.2, hg', and_self, ite_true]; ring
      · simp [hg']
    have t2 : ∀ f ∈ pinSet net y, markedAuxiliaryWeight θ *
        (if physicalCanonical net θ.1 x ∧ physicalCanonical net θ.1 y ∧ physicalCanonical net θ.1 f
          then reqVal net θ ((fun e => if e = x then Phi (m x) z else if e = y then Psi (m y)
            else Ret) x) x *
            reqVal net θ ((fun e => if e = x then Phi (m x) z else if e = y then Psi (m y)
              else Ret) y) y *
            reqVal net θ ((fun e => if e = x then Phi (m x) z else if e = y then Psi (m y)
              else Ret) f) f else 0) =
        markedAuxiliaryWeight θ * (reqVal net θ (Phi (m x) z) x *
          (reqVal net θ (Psi (m y)) y *
            (if physicalCanonical net θ.1 f then reqVal net θ Ret f else 0))) := by
      intro f hf
      simp only [if_pos rfl, if_neg hxy.symm, if_neg (hpy f hf).1, if_neg (hpy f hf).2]
      by_cases hf' : physicalCanonical net θ.1 f
      · simp only [hc.1, hc.2, hf', and_self, ite_true]; ring
      · simp [hf']
    have t3 : ∀ g ∈ pinSet net x, ∀ f ∈ pinSet net y, markedAuxiliaryWeight θ *
        (if physicalCanonical net θ.1 x ∧ physicalCanonical net θ.1 y ∧
            physicalCanonical net θ.1 g ∧ physicalCanonical net θ.1 f then
          reqVal net θ ((fun e => if e = x then Psi (m x) else if e = y then Psi (m y)
            else Ret) x) x *
          reqVal net θ ((fun e => if e = x then Psi (m x) else if e = y then Psi (m y)
            else Ret) y) y *
          reqVal net θ ((fun e => if e = x then Psi (m x) else if e = y then Psi (m y)
            else Ret) g) g *
          reqVal net θ ((fun e => if e = x then Psi (m x) else if e = y then Psi (m y)
            else Ret) f) f else 0) =
        markedAuxiliaryWeight θ * ((reqVal net θ (Psi (m x)) x *
          (if physicalCanonical net θ.1 g then reqVal net θ Ret g else 0)) *
          (reqVal net θ (Psi (m y)) y *
            (if physicalCanonical net θ.1 f then reqVal net θ Ret f else 0))) := by
      intro g hg f hf
      simp only [if_pos rfl, if_neg hxy.symm, if_neg (hpx g hg).1, if_neg (hpx g hg).2,
        if_neg (hpy f hf).1, if_neg (hpy f hf).2]
      by_cases hg' : physicalCanonical net θ.1 g <;> by_cases hf' : physicalCanonical net θ.1 f
      · simp only [hc.1, hc.2, hg', hf', and_self, ite_true]; ring
      · simp [hf']
      · simp [hg']
      · simp [hg']
    rw [Finset.sum_congr rfl t1, Finset.sum_congr rfl t2,
      Finset.sum_congr rfl (fun g hg => Finset.sum_congr rfl (t3 g hg))]
    have s1 : (∑ g ∈ pinSet net x, markedAuxiliaryWeight θ * (reqVal net θ (Psi (m x)) x *
          (if physicalCanonical net θ.1 g then reqVal net θ Ret g else 0) *
            reqVal net θ (Phi (m y) z) y)) =
        markedAuxiliaryWeight θ * (reqVal net θ (Psi (m x)) x *
          (∑ g ∈ pinSet net x, (if physicalCanonical net θ.1 g then reqVal net θ Ret g else 0)) *
            reqVal net θ (Phi (m y) z) y) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      all_goals (apply Finset.sum_congr rfl; intro g _; ring)
    have s2 : (∑ f ∈ pinSet net y, markedAuxiliaryWeight θ * (reqVal net θ (Phi (m x) z) x *
          (reqVal net θ (Psi (m y)) y *
            (if physicalCanonical net θ.1 f then reqVal net θ Ret f else 0)))) =
        markedAuxiliaryWeight θ * (reqVal net θ (Phi (m x) z) x * (reqVal net θ (Psi (m y)) y *
          (∑ f ∈ pinSet net y, (if physicalCanonical net θ.1 f then reqVal net θ Ret f else 0)))) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      all_goals (apply Finset.sum_congr rfl; intro f _; ring)
    have s3 : (∑ g ∈ pinSet net x, ∑ f ∈ pinSet net y, markedAuxiliaryWeight θ *
        ((reqVal net θ (Psi (m x)) x *
          (if physicalCanonical net θ.1 g then reqVal net θ Ret g else 0)) *
          (reqVal net θ (Psi (m y)) y *
            (if physicalCanonical net θ.1 f then reqVal net θ Ret f else 0)))) =
        markedAuxiliaryWeight θ * ((reqVal net θ (Psi (m x)) x *
          (∑ g ∈ pinSet net x, (if physicalCanonical net θ.1 g then reqVal net θ Ret g else 0))) *
          (reqVal net θ (Psi (m y)) y *
            (∑ f ∈ pinSet net y, (if physicalCanonical net θ.1 f then reqVal net θ Ret f else 0)))) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      all_goals (apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _; ring)
    rw [s1, s2, s3, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · have hall : ¬ ∀ e ∈ ({x, y} : Finset E), physicalCanonical net θ.1 e := by
      intro h
      exact hc ⟨h x (by simp), h y (by simp)⟩
    rw [if_neg hall, if_neg hc]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero]
    · ring
    · intro g _; apply Finset.sum_eq_zero; intro f _
      rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), mul_zero]
    · intro f _; rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), mul_zero]
    · intro g _; rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), mul_zero]


theorem canonical_same_eq (net : CompletePhysicalIncidence E B R) (u : B → InjectionState) (g y : E)
    (hg : physicalCanonical net u g) (hy : physicalCanonical net u y)
    (hs : net.source g = net.source y) (hc : net.column g = net.column y) : g = y := by
  have h1 := canonicalEdge_of_realized net u g hg
  have h2 := canonicalEdge_of_realized net u y hy
  rw [hs, hc, h2] at h1
  exact h1.symm

theorem psi_ret_zero (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (f : RescueRequirement → Bool → ℝ) (x : E) :
    reqVal net θ (Psi f) x * reqVal net θ Ret x = 0 := by
  unfold reqVal Psi Ret
  cases physicalRescueRequirement net θ x <;> simp

/-- Expansion of the exact inclusion of a pair in one block. -/
theorem pair_same_expand (net : CompletePhysicalIncidence E B R)
    (m : E → RescueRequirement → Bool → ℝ) (x y : E) (hxy : x ≠ y)
    (hsrc : net.source x = net.source y) (hcol : net.column x ≠ net.column y) (z : ℝ) :
    (∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
      (if ∀ e ∈ ({x, y} : Finset E), physicalCanonical net θ.1 e then
        lawIntegrand net m {x, y} θ z else 0)) =
      exactAv net {x, y} (fun e => Phi (m e) z)
      - z ^ 2 * exactAv net {x, y}
          (fun e => if e = x then Psi (m x) else fun r fl => Ret r fl * Phi (m y) z r fl)
      - z ^ 2 * exactAv net {x, y}
          (fun e => if e = x then (fun r fl => Ret r fl * Phi (m x) z r fl) else Psi (m y)) := by
  classical
  have hocc : ∀ θ : MarkedAuxiliary B R, ∀ a b : E, a ≠ b → net.source a = net.source b →
      net.column a ≠ net.column b → physicalCanonical net θ.1 a → physicalCanonical net θ.1 b →
      reqVal net θ (Psi (m a)) a * realIndicator (markedOccupied net θ (net.source a) ≠ ∅) =
        reqVal net θ (Psi (m a)) a * reqVal net θ Ret b := by
    intro θ a b hab hs hc ha hb
    rw [psi_occ net θ _ a ha, ← Finset.mul_sum]
    congr 1
    have hbpin : b ∈ pinSet net a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm, fun h => hc h.symm⟩
    rw [Finset.sum_eq_single b]
    · rw [if_pos hb]
    · intro g hg hgb
      have hg' := (Finset.mem_filter.mp hg).2
      split_ifs with hgc
      · exfalso
        apply hgb
        apply canonical_same_eq net θ.1 g b hgc hb (hg'.1.trans hs)
        have h1 := hg'.2
        revert h1 hc
        generalize net.column g = c1
        generalize net.column a = c2
        generalize net.column b = c3
        intro hc h1
        fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> simp_all
      · rfl
    · intro h; exact (h hbpin).elim
  rw [exactAv_pair net x y hxy, exactAv_pair net x y hxy, exactAv_pair net x y hxy,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro θ _
  by_cases hc : physicalCanonical net θ.1 x ∧ physicalCanonical net θ.1 y
  · have hall : ∀ e ∈ ({x, y} : Finset E), physicalCanonical net θ.1 e := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hc.1
      · exact hc.2
    rw [if_pos hall, if_pos hc, if_pos hc, if_pos hc]
    unfold lawIntegrand
    rw [Finset.prod_pair hxy, mul_assoc (z ^ 2), mul_assoc (z ^ 2),
      hocc θ x y hxy hsrc hcol hc.1 hc.2, hocc θ y x hxy.symm hsrc.symm (Ne.symm hcol) hc.2 hc.1]
    simp only [if_pos rfl, if_neg hxy.symm, ite_true, if_true]
    have h0 := psi_ret_zero net θ (m x) x
    have h0' := psi_ret_zero net θ (m y) y
    have e1 : reqVal net θ (fun r fl => Ret r fl * Phi (m y) z r fl) y =
        reqVal net θ Ret y * reqVal net θ (Phi (m y) z) y := rfl
    have e2 : reqVal net θ (fun r fl => Ret r fl * Phi (m x) z r fl) x =
        reqVal net θ Ret x * reqVal net θ (Phi (m x) z) x := rfl
    rw [e1, e2]
    linear_combination (markedAuxiliaryWeight θ * z ^ 4 * reqVal net θ (Psi (m y)) y *
      reqVal net θ Ret y) * h0
  · have hall : ¬ ∀ e ∈ ({x, y} : Finset E), physicalCanonical net θ.1 e := by
      intro h
      exact hc ⟨h x (by simp), h y (by simp)⟩
    rw [if_neg hall, if_neg hc, if_neg hc, if_neg hc]
    ring

end PoissonReserve.Paper1
