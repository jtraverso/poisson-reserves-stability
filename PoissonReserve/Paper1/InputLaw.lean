module

public import PoissonReserve.MarkedRequirementIntegration

@[expose] public section

/-!
# Paper 1, formula (3): the inclusion law of the marked input matching

Manuscript `paper1-poisson-reserve-en.md`, §2.2 formula (3) and Appendix B,
Lemma B.3(a),(b).

The auxiliary variables are `θ = (U, G, Z) : MarkedAuxiliary B R`
(six-state injections per block, gates with `P(G_i = 1) = 3/4`, one fair bit per
physical row); their law is `markedAuxiliaryWeight`.  The base marked matching is
`N₀(θ) = markedBaseEdges net θ`.  A set `S` of physical edges is a *matching* when
it is `compatibleSet (physicalCompatible ·)`, i.e. its edges have pairwise distinct
rows and pairwise distinct (block, column) pairs.  `S ∩ E_i` is
`S.filter (fun e => net.source e = i)`, and `(2)_k = Nat.descFactorial 2 k`.

Main results:
* `inputLaw_inclusion_formula` : formula (3) for `N₀(ξ)`, `ξ ∼ w`;
* `inputLaw_inclusion_incompatible` : the mass vanishes on non-matchings;
* `markedJoint_auxiliary_marginal` : Lemma B.3(a), `ξ'`-marginal of `markedJointWeight`;
* `markedJoint_inclusion_formula` : formula (3) for `P = N₀(ξ')` under the joint law.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-! ### Membership in the base marked matching -/

theorem inputLaw_mem_base_iff (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E) :
    e ∈ markedBaseEdges net θ ↔
      physicalCanonical net θ.1 e ∧ θ.2.1 (net.source e) = true ∧
        θ.2.2 (net.row e) = net.label e := by
  constructor
  · intro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hocc : p.2 ∈ markedOccupied net θ p.1 := (Finset.mem_filter.mp hp).2
    have hc := (Finset.mem_filter.mp hocc).2
    have hs := canonicalEdge_spec net θ.1 p.1 p.2
    refine ⟨canonicalEdge_is_realized net θ.1 p.1 p.2, ?_, hc.2⟩
    rw [hs.1]
    exact hc.1
  · rintro ⟨hc, hg, hl⟩
    have he := canonicalEdge_of_realized net θ.1 e hc
    refine Finset.mem_image.mpr ⟨(net.source e, columnBool (net.column e)), ?_, he⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, ?_⟩
    show θ.2.2 (net.row (canonicalEdge net θ.1 (net.source e) (columnBool (net.column e)))) =
      net.label (canonicalEdge net θ.1 (net.source e) (columnBool (net.column e)))
    rw [he]
    exact hl

/-- Per-coordinate form of `S ⊆ N₀(θ)`: injection constraints per block, gate
constraints per block, category constraints per row. -/
def inputInjOK (net : CompletePhysicalIncidence E B R) (S : Finset E) (b : B)
    (v : InjectionState) : Prop :=
  ∀ e ∈ S, net.source e = b → injectionRow v (net.column e) = net.slot b e

def inputGateOK (net : CompletePhysicalIncidence E B R) (S : Finset E) (b : B)
    (z : Bool) : Prop :=
  (∃ e ∈ S, net.source e = b) → z = true

def inputCatOK (net : CompletePhysicalIncidence E B R) (S : Finset E) (r : R)
    (z : Bool) : Prop :=
  ∀ e ∈ S, net.row e = r → z = net.label e

theorem inputLaw_subset_base_iff (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (S : Finset E) :
    S ⊆ markedBaseEdges net θ ↔
      (∀ b, inputInjOK net S b (θ.1 b)) ∧ (∀ b, inputGateOK net S b (θ.2.1 b)) ∧
        (∀ r, inputCatOK net S r (θ.2.2 r)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro b e he rfl
      exact ((inputLaw_mem_base_iff net θ e).1 (h he)).1
    · rintro b ⟨e, he, rfl⟩
      exact ((inputLaw_mem_base_iff net θ e).1 (h he)).2.1
    · rintro r e he rfl
      exact ((inputLaw_mem_base_iff net θ e).1 (h he)).2.2
  · rintro ⟨h1, h2, h3⟩ e he
    exact (inputLaw_mem_base_iff net θ e).2 ⟨h1 _ e he rfl, h2 _ ⟨e, he, rfl⟩, h3 _ e he rfl⟩

/-! ### Factorization of the inclusion mass -/

def inputInjFactor (net : CompletePhysicalIncidence E B R) (S : Finset E) (b : B)
    (v : InjectionState) : ℝ := by
  classical
  exact (1/6 : ℝ) * (if inputInjOK net S b v then 1 else 0)

def inputGateFactor (net : CompletePhysicalIncidence E B R) (S : Finset E) (b : B)
    (z : Bool) : ℝ := by
  classical
  exact (if z then (3/4 : ℝ) else 1/4) * (if inputGateOK net S b z then 1 else 0)

def inputCatFactor (net : CompletePhysicalIncidence E B R) (S : Finset E) (r : R)
    (z : Bool) : ℝ := by
  classical
  exact (1/2 : ℝ) * (if inputCatOK net S r z then 1 else 0)

theorem inputLaw_factor_pointwise (net : CompletePhysicalIncidence E B R) (S : Finset E)
    (θ : MarkedAuxiliary B R) :
    (if S ⊆ markedBaseEdges net θ then markedAuxiliaryWeight θ else 0) =
      (∏ b, inputInjFactor net S b (θ.1 b)) * (∏ b, inputGateFactor net S b (θ.2.1 b)) *
        (∏ r, inputCatFactor net S r (θ.2.2 r)) := by
  classical
  simp only [inputInjFactor, inputGateFactor, inputCatFactor, Finset.prod_mul_distrib,
    Fintype.prod_boole]
  simp only [markedAuxiliaryWeight, injectionProductWeight, productChoiceWeight]
  by_cases h : S ⊆ markedBaseEdges net θ
  · obtain ⟨h1, h2, h3⟩ := (inputLaw_subset_base_iff net θ S).1 h
    rw [if_pos h, if_pos h1, if_pos h2, if_pos h3]
    ring
  · rw [if_neg h]
    have hn := mt (inputLaw_subset_base_iff net θ S).2 h
    by_cases h1 : ∀ b, inputInjOK net S b (θ.1 b)
    · by_cases h2 : ∀ b, inputGateOK net S b (θ.2.1 b)
      · have h3 : ¬ ∀ r, inputCatOK net S r (θ.2.2 r) := fun h3 => hn ⟨h1, h2, h3⟩
        rw [if_neg h3]
        ring
      · rw [if_neg h2]
        ring
    · rw [if_neg h1]
      ring

theorem inputLaw_sum_triple {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (a : α → ℝ) (b : β → ℝ) (c : γ → ℝ) :
    ∑ x : α × β × γ, a x.1 * b x.2.1 * c x.2.2 = (∑ x, a x) * (∑ y, b y) * (∑ z, c z) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]

/-! ### The three local factors -/

theorem inputGate_block (net : CompletePhysicalIncidence E B R) (S : Finset E) (b : B) :
    ∑ z : Bool, inputGateFactor net S b z = if ∃ e ∈ S, net.source e = b then 3/4 else 1 := by
  classical
  unfold inputGateFactor inputGateOK
  by_cases h : ∃ e ∈ S, net.source e = b
  · simp [h]
  · simp [h]
    norm_num

theorem inputCat_block (net : CompletePhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (r : R) :
    ∑ z : Bool, inputCatFactor net S r z = if ∃ e ∈ S, net.row e = r then 1/2 else 1 := by
  classical
  unfold inputCatFactor
  by_cases h : ∃ e ∈ S, net.row e = r
  · obtain ⟨e, he, rfl⟩ := h
    have hiff : ∀ z, inputCatOK net S (net.row e) z ↔ z = net.label e := by
      intro z
      constructor
      · intro hz
        exact hz e he rfl
      · intro hz f hf hfr
        by_cases hfe : f = e
        · rw [hfe]
          exact hz
        · exact absurd hfr (hS f hf e he hfe).1
    have hz : ∀ z, (if inputCatOK net S (net.row e) z then (1 : ℝ) else 0) =
        if z = net.label e then 1 else 0 := by
      intro z
      by_cases hz : z = net.label e
      · rw [if_pos ((hiff z).2 hz), if_pos hz]
      · rw [if_neg (mt (hiff z).1 hz), if_neg hz]
    simp only [hz]
    rw [if_pos ⟨e, he, rfl⟩]
    simp
  · have hall : ∀ z, inputCatOK net S r z := by
      intro z f hf hfr
      exact absurd ⟨f, hf, hfr⟩ h
    simp only [hall, if_true, if_neg h]
    norm_num

theorem inputInj_block (net : CompletePhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (b : B) :
    (∑ v : InjectionState, inputInjFactor net S b v) =
        1 / (Nat.descFactorial 3 (S.filter (fun e => net.source e = b)).card : ℝ) ∧
      (S.filter (fun e => net.source e = b)).card ≤ 2 := by
  classical
  let Sb := S.filter (fun e => net.source e = b)
  let D : Finset LocalAssignment := Sb.image (fun e => (net.column e, net.slot b e))
  have hmem : ∀ e ∈ Sb, e ∈ S ∧ net.source e = b := fun e he => Finset.mem_filter.mp he
  -- distinct edges of `S ∩ E_b` have distinct columns and distinct slots
  have hsep : ∀ e ∈ Sb, ∀ f ∈ Sb, e ≠ f →
      net.column e ≠ net.column f ∧ net.slot b e ≠ net.slot b f := by
    intro e he f hf hef
    obtain ⟨heS, heb⟩ := hmem e he
    obtain ⟨hfS, hfb⟩ := hmem f hf
    have hc := hS e heS f hfS hef
    refine ⟨?_, ?_⟩
    · rcases hc.2 with hs | hcol
      · exact absurd (heb.trans hfb.symm) hs
      · exact hcol
    · intro hslot
      exact hc.1 ((net.rowSlot b e f (Or.inl heb) (Or.inl hfb)).mp hslot)
  have hinj : Set.InjOn (fun e => (net.column e, net.slot b e)) (Sb : Set E) := by
    intro e he f hf hef
    by_contra hne
    have := hsep e he f hf hne
    exact this.1 (congrArg Prod.fst hef)
  have hcard : D.card = Sb.card := Finset.card_image_of_injOn hinj
  have hpair : ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 ∨ p.2 = q.2 → p = q := by
    intro p hp q hq hpq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hq
    by_cases hef : e = f
    · rw [hef]
    · have := hsep e he f hf hef
      rcases hpq with h1 | h2
      · exact absurd h1 this.1
      · exact absurd h2 this.2
  have hD2 : D.card ≤ 2 := by
    have h := Finset.card_le_card_of_injOn (fun p : LocalAssignment => p.1)
      (s := D) (t := (Finset.univ : Finset (Fin 2)))
      (by intro p _; exact Finset.mem_univ _)
      (by
        intro p hp q hq hpq
        exact hpair p hp q hq (Or.inl hpq))
    simpa using h
  have hcompat : localAssignmentsCompatible D ∅ := by
    refine ⟨hD2, by simpa using hD2.trans (by norm_num), hpair, ?_⟩
    intro p _
    simp
  have hcoef := (six_injection_coefficient_identity D ∅ hcompat).1
  have hreal : ∀ v, realizesAssignments D v ↔ inputInjOK net S b v := by
    intro v
    constructor
    · intro hv e he heb
      exact hv _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heb⟩, rfl⟩)
    · intro hv p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heS, heb⟩ := hmem e he
      exact hv e heS heb
  refine ⟨?_, hcard ▸ hD2⟩
  have hsum : (∑ v : InjectionState, inputInjFactor net S b v) =
      ((localBaseCoefficient D : ℚ) : ℝ) := by
    unfold localBaseCoefficient inputInjFactor
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : inputInjOK net S b v
    · rw [if_pos hv, if_pos ((hreal v).2 hv)]
      norm_num
    · rw [if_neg hv, if_neg (mt (hreal v).1 hv)]
      norm_num
  rw [hsum, hcoef, hcard]
  push_cast
  rfl

/-! ### Formula (3) -/

/-- **Paper 1, formula (3)** (§2.2; Appendix B, Lemma B.3(b) via the representation
`P = N₀(ξ')`, `ξ' ∼ w`).  For every matching `S` of physical edges
(`compatibleSet (physicalCompatible ·) S`: distinct rows, distinct block-columns),
the probability under `markedAuxiliaryWeight` that the base marked matching
`N₀(ξ) = markedBaseEdges net ξ` contains `S` is `4^{-|S|} / ∏_i (2)_{|S ∩ E_i|}`. -/
theorem inputLaw_inclusion_formula (net : CompletePhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) :
    inclusionMass markedAuxiliaryWeight (markedBaseEdges net) S =
      (1/4 : ℝ) ^ S.card /
        ∏ i : B, (Nat.descFactorial 2 (S.filter (fun e => net.source e = i)).card : ℝ) := by
  classical
  have step1 : inclusionMass markedAuxiliaryWeight (markedBaseEdges net) S =
      ∑ θ : MarkedAuxiliary B R, (∏ b, inputInjFactor net S b (θ.1 b)) *
        (∏ b, inputGateFactor net S b (θ.2.1 b)) * (∏ r, inputCatFactor net S r (θ.2.2 r)) := by
    unfold inclusionMass
    exact Finset.sum_congr rfl (fun θ _ => inputLaw_factor_pointwise net S θ)
  rw [step1, inputLaw_sum_triple (fun u : B → InjectionState => ∏ b, inputInjFactor net S b (u b))
    (fun g : B → Bool => ∏ b, inputGateFactor net S b (g b))
    (fun η : R → Bool => ∏ r, inputCatFactor net S r (η r))]
  rw [← Fintype.prod_sum, ← Fintype.prod_sum, ← Fintype.prod_sum]
  rw [Finset.prod_congr rfl (fun b _ => (inputInj_block net S hS b).1),
    Finset.prod_congr rfl (fun b _ => inputGate_block net S b),
    Finset.prod_congr rfl (fun r _ => inputCat_block net S hS r)]
  -- the category product
  have hrow : (∏ r : R, if ∃ e ∈ S, net.row e = r then (1/2 : ℝ) else 1) =
      (1/2 : ℝ) ^ S.card := by
    have hc : ∀ r : R, (if ∃ e ∈ S, net.row e = r then (1/2 : ℝ) else 1) =
        if r ∈ S.image net.row then (1/2 : ℝ) else 1 := by
      intro r
      by_cases h : ∃ e ∈ S, net.row e = r
      · rw [if_pos h, if_pos (Finset.mem_image.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (Finset.mem_image.mp h'))]
    rw [Finset.prod_congr rfl (fun r _ => hc r), Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, Finset.card_image_of_injOn]
    intro e he f hf hef
    by_contra hne
    exact (hS e he f hf hne).1 hef
  rw [hrow]
  have hcardS : S.card = ∑ b : B, (S.filter (fun e => net.source e = b)).card :=
    Finset.card_eq_sum_card_fiberwise (by intro x _; exact Finset.mem_univ _)
  rw [hcardS, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro b _
  have hk := (inputInj_block net S hS b).2
  have hne : (∃ e ∈ S, net.source e = b) ↔ (S.filter (fun e => net.source e = b)).card ≠ 0 := by
    rw [Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty,
      Finset.filter_nonempty_iff]
  simp only [hne]
  generalize (S.filter (fun e => net.source e = b)).card = k at hk ⊢
  interval_cases k <;> norm_num [Nat.descFactorial]

/-- Formula (3), incompatible sets: if `S` is not a matching, then `N₀(ξ) ⊇ S` never
happens, so its probability is zero. -/
theorem inputLaw_inclusion_incompatible (net : CompletePhysicalIncidence E B R) (S : Finset E)
    (hS : ¬ compatibleSet (physicalCompatible net.toPhysicalIncidence) S) :
    inclusionMass markedAuxiliaryWeight (markedBaseEdges net) S = 0 := by
  unfold inclusionMass
  apply Finset.sum_eq_zero
  intro θ _
  rw [if_neg]
  intro hsub
  exact hS (compatibleSet_subset (markedBase_compatible net θ) hsub)

/-! ### The marked matching `P = N₀(ξ')` of the joint law -/

/-- **Paper 1, Lemma B.3(a), `ξ'`-marginal.**  Summing the joint density
`markedJointWeight = w(ξ') · |𝔐(V)|⁻¹ · ∏_i κ_i(T; N₀(ξ'))` over the bank `T`
returns `w(ξ')` (pairing `T ↦ τ_i T`, `κ_i(T) + κ_i(τ_i T) = 2`, packaged in
`completionDensity_normalized`). -/
theorem markedJoint_auxiliary_marginal [Fintype V] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) :
    ∑ σ : BankState V, markedJointWeight net emb (θ, σ) = markedAuxiliaryWeight θ := by
  unfold markedJointWeight
  show ∑ σ, markedAuxiliaryWeight θ * markedBankWeight (markedOwnedColumnData net emb θ)
    Finset.univ σ = markedAuxiliaryWeight θ
  rw [← Finset.mul_sum, (markedBankWeight_probability (markedOwnedColumnData net emb θ)
    Finset.univ).2, mul_one]

/-- **Paper 1, formula (3) for the marked matching `P` of the joint law** (Lemma B.3(b)):
under `markedJointWeight`, `P = N₀(ξ') = markedBaseEdges net ξ'` satisfies
`P(S ⊆ P) = 4^{-|S|} / ∏_i (2)_{|S ∩ E_i|}` for every matching `S`. -/
theorem markedJoint_inclusion_formula [Fintype V] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) :
    inclusionMass (markedJointWeight net emb) (fun x => markedBaseEdges net x.1) S =
      (1/4 : ℝ) ^ S.card /
        ∏ i : B, (Nat.descFactorial 2 (S.filter (fun e => net.source e = i)).card : ℝ) := by
  rw [← inputLaw_inclusion_formula net S hS]
  unfold inclusionMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro θ _
  by_cases h : S ⊆ markedBaseEdges net θ
  · simp only [h, if_true]
    exact markedJoint_auxiliary_marginal net emb θ
  · simp [h]

/-- Formula (3) for `P`, incompatible sets. -/
theorem markedJoint_inclusion_incompatible [Fintype V] [DecidableEq V]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : ¬ compatibleSet (physicalCompatible net.toPhysicalIncidence) S) :
    inclusionMass (markedJointWeight net emb) (fun x => markedBaseEdges net x.1) S = 0 := by
  unfold inclusionMass
  apply Finset.sum_eq_zero
  intro x _
  rw [if_neg]
  intro hsub
  exact hS (compatibleSet_subset (markedBase_compatible net x.1) hsub)

end PoissonReserve.R019
