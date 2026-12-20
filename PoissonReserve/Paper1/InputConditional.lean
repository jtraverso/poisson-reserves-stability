module

public import PoissonReserve.Paper1.InputLaw
public import PoissonReserve.MarkedBankMarginals

@[expose] public section

/-!
# Paper 1, Lemma B.3(c) and formula (4): conditional structure of the joint input law

Manuscript `paper1-poisson-reserve-en.md`, Appendix B, Lemma B.3(c) and Lemma B.4
(formula (4) of §2.2).

The joint law of `(ξ', T)` is `markedJointWeight net emb`
(`= w(ξ') · |𝔐(V)|⁻¹ · ∏_i κ_i(T; N₀(ξ'))`, Lemma B.2), and `P = N₀(ξ') =
markedBaseEdges net ξ'`.  The factor `κ_i` is `completionKappa` of the owned-column
data `markedOwnedColumnData net emb ξ'`; we prove that it depends on `ξ'` only
through `P`.  For a set `P` we fix a representative `ξ'` with `N₀(ξ') = P` (if one
exists) and write `inputBankKernel net emb P σ = |𝔐(V)|⁻¹ ∏_i κ_i(σ; P)`.

Conditional expectations given `P` are written in finite-sum form:
`markedJointCondSum net emb P X = ∑_{(ξ',T) : N₀(ξ') = P} J(ξ',T) X(ξ',T)`, and
`markedJointCondExp = markedJointCondSum X / markedJointCondSum 1`.

Main results:
* `markedJoint_factorization` : the joint weight on `{N₀(ξ') = P}` factorizes;
* `markedJoint_conditional_independence` (cross-multiplied form) and
  `markedJoint_conditional_expectation_factor` (`E[FG | P] = E[F | P] E[G | P]`);
* `markedJoint_conditional_auxiliary_law`, `markedJoint_conditional_bank_law`;
* `markedInput_formula4_given_aux`, `markedInput_formula4_given_P` : formula (4).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

/-! ### `κ_i(T; ·)` depends on `ξ'` only through `P = N₀(ξ')` -/

theorem inputColumn_roundtrip (c : Fin 2) : boolColumn (columnBool c) = c := by
  fin_cases c <;> rfl

theorem inputBase_canonical_mem (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (i : B) (t : Bool) (ht : t ∈ markedOccupied net θ i) :
    canonicalEdge net θ.1 i t ∈ markedBaseEdges net θ :=
  Finset.mem_image.mpr ⟨(i, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩

theorem inputBase_edge_eq (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (e : E) (he : e ∈ markedBaseEdges net θ) (i : B) (t : Bool)
    (hsrc : net.source e = i) (hcol : net.column e = boolColumn t) :
    e = canonicalEdge net θ.1 i t := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
  have hs := canonicalEdge_spec net θ.1 p.1 p.2
  have h1 : p.1 = i := hs.1.symm.trans hsrc
  have h2 : p.2 = t := boolColumn_injective (hs.2.2.symm.trans hcol)
  rw [h1, h2]

theorem inputBase_occupied_iff (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (i : B) (t : Bool) :
    t ∈ markedOccupied net θ i ↔
      ∃ e ∈ markedBaseEdges net θ, net.source e = i ∧ net.column e = boolColumn t := by
  constructor
  · intro ht
    have hs := canonicalEdge_spec net θ.1 i t
    exact ⟨canonicalEdge net θ.1 i t, inputBase_canonical_mem net θ i t ht, hs.1, hs.2.2⟩
  · rintro ⟨e, he, hsrc, hcol⟩
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp he
    have hs := canonicalEdge_spec net θ.1 p.1 p.2
    rw [← hpe] at hsrc hcol
    have h1 : p.1 = i := hs.1.symm.trans hsrc
    have h2 : p.2 = t := boolColumn_injective (hs.2.2.symm.trans hcol)
    have hocc : p.2 ∈ markedOccupied net θ p.1 := (Finset.mem_filter.mp hp).2
    rw [h1, h2] at hocc
    exact hocc

theorem inputBase_occupied_congr (net : CompletePhysicalIncidence E B R)
    {θ θ' : MarkedAuxiliary B R} (h : markedBaseEdges net θ = markedBaseEdges net θ') (i : B) :
    markedOccupied net θ i = markedOccupied net θ' i := by
  ext t
  rw [inputBase_occupied_iff, inputBase_occupied_iff, h]

theorem inputBase_canonical_congr (net : CompletePhysicalIncidence E B R)
    {θ θ' : MarkedAuxiliary B R} (h : markedBaseEdges net θ = markedBaseEdges net θ')
    (i : B) (t : Bool) (ht : t ∈ markedOccupied net θ i) :
    canonicalEdge net θ.1 i t = canonicalEdge net θ'.1 i t := by
  have hs := canonicalEdge_spec net θ.1 i t
  have hmem : canonicalEdge net θ.1 i t ∈ markedBaseEdges net θ' := by
    rw [← h]
    exact inputBase_canonical_mem net θ i t ht
  exact inputBase_edge_eq net θ' _ hmem i t hs.1 hs.2.2

theorem completionKappa_congr_data (D D' : OwnedColumnData B V) (i : B)
    (hcol : D.column = D'.column) (hocc : D.occupied i = D'.occupied i)
    (hrow : ∀ t ∈ D.occupied i, D.row i t = D'.row i t) (σ : BankState V) :
    completionKappa D i σ = completionKappa D' i σ := by
  have hg : completionGood D i σ ↔ completionGood D' i σ := by
    constructor
    · rintro ⟨t, ht, h⟩
      refine ⟨t, by rw [← hocc]; exact ht, ?_⟩
      rw [← hrow t ht, ← hcol]
      exact h
    · rintro ⟨t, ht, h⟩
      have ht' : t ∈ D.occupied i := by rw [hocc]; exact ht
      refine ⟨t, ht', ?_⟩
      rw [hrow t ht', hcol]
      exact h
  have hb : completionBad D i σ ↔ completionBad D' i σ := by
    constructor
    · rintro ⟨t, ht, h⟩
      refine ⟨t, by rw [← hocc]; exact ht, ?_⟩
      rw [← hrow t ht, ← hcol]
      exact h
    · rintro ⟨t, ht, h⟩
      have ht' : t ∈ D.occupied i := by rw [hocc]; exact ht
      refine ⟨t, ht', ?_⟩
      rw [hrow t ht', hcol]
      exact h
  unfold completionKappa
  by_cases g : completionGood D i σ
  · rw [if_pos g, if_pos (hg.1 g)]
  · rw [if_neg g, if_neg (mt hg.2 g)]
    by_cases b : completionBad D i σ
    · rw [if_pos b, if_pos (hb.1 b)]
    · rw [if_neg b, if_neg (mt hb.2 b)]

/-- `κ_i(T; N₀(ξ'))` depends on `ξ'` only through `P = N₀(ξ')`. -/
theorem markedKappa_base_congr (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) {θ θ' : MarkedAuxiliary B R}
    (h : markedBaseEdges net θ = markedBaseEdges net θ') (i : B) (σ : BankState V) :
    completionKappa (markedOwnedColumnData net emb θ) i σ =
      completionKappa (markedOwnedColumnData net emb θ') i σ := by
  apply completionKappa_congr_data (markedOwnedColumnData net emb θ)
    (markedOwnedColumnData net emb θ') i rfl (inputBase_occupied_congr net h i)
  intro t ht
  show emb.rowVertex (net.row (canonicalEdge net θ.1 i t)) =
    emb.rowVertex (net.row (canonicalEdge net θ'.1 i t))
  rw [inputBase_canonical_congr net h i t ht]

theorem markedBankWeight_base_congr (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) {θ θ' : MarkedAuxiliary B R}
    (h : markedBaseEdges net θ = markedBaseEdges net θ') (σ : BankState V) :
    markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ =
      markedBankWeight (markedOwnedColumnData net emb θ') Finset.univ σ := by
  unfold markedBankWeight completionDensity
  rw [Finset.prod_congr rfl (fun i _ => markedKappa_base_congr net emb h i σ)]

/-! ### The conditional bank kernel `|𝔐(V)|⁻¹ ∏_i κ_i(·; P)` -/

/-- A representative `ξ'` with `N₀(ξ') = P` (arbitrary if `P` is not realizable). -/
def inputRepresentative (net : CompletePhysicalIncidence E B R) (P : Finset E) :
    MarkedAuxiliary B R :=
  @Classical.epsilon _ ⟨(fun _ => 0, (fun _ => false, fun _ => false))⟩
    (fun θ => markedBaseEdges net θ = P)

theorem inputRepresentative_spec (net : CompletePhysicalIncidence E B R) (P : Finset E)
    (h : ∃ θ : MarkedAuxiliary B R, markedBaseEdges net θ = P) :
    markedBaseEdges net (inputRepresentative net P) = P :=
  Classical.epsilon_spec h

/-- The owned-column data of `P` (rows of `P_i` and the columns of each block). -/
def inputColumnData (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E) : OwnedColumnData B V :=
  markedOwnedColumnData net emb (inputRepresentative net P)

/-- The conditional law of `T` given `P`: `|𝔐(V)|⁻¹ ∏_i κ_i(T; P)`. -/
def inputBankKernel (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E) (σ : BankState V) : ℝ :=
  uniformBankWeight σ * ∏ i, completionKappa (inputColumnData net emb P) i σ

theorem inputBankKernel_eq (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E) (σ : BankState V) :
    inputBankKernel net emb P σ =
      markedBankWeight (inputColumnData net emb P) Finset.univ σ := rfl

theorem inputBankKernel_probability [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (P : Finset E) : probabilityWeights (inputBankKernel net emb P) := by
  have h := markedBankWeight_probability (inputColumnData net emb P) Finset.univ
  have he : inputBankKernel net emb P =
      markedBankWeight (inputColumnData net emb P) Finset.univ := by
    funext σ
    exact inputBankKernel_eq net emb P σ
  rw [he]
  exact h

/-! ### Lemma B.3(c): factorization and conditional independence -/

/-- **Paper 1, Lemma B.3(c), factorization.**  On the event `{N₀(ξ') = P}` the joint
density factorizes as `[w(ξ') 1{N₀(ξ') = P}] · [|𝔐(V)|⁻¹ ∏_i κ_i(T; P)]`. -/
theorem markedJoint_factorization (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E) (θ : MarkedAuxiliary B R)
    (σ : BankState V) :
    (if markedBaseEdges net θ = P then markedJointWeight net emb (θ, σ) else 0) =
      (if markedBaseEdges net θ = P then markedAuxiliaryWeight θ else 0) *
        (uniformBankWeight σ * ∏ i, completionKappa (inputColumnData net emb P) i σ) := by
  by_cases h : markedBaseEdges net θ = P
  · rw [if_pos h, if_pos h]
    have hrep := inputRepresentative_spec net P ⟨θ, h⟩
    change markedAuxiliaryWeight θ * markedBankWeight (markedOwnedColumnData net emb θ)
      Finset.univ σ = markedAuxiliaryWeight θ * inputBankKernel net emb P σ
    rw [inputBankKernel_eq, markedBankWeight_base_congr net emb (h.trans hrep.symm) σ]
    rfl
  · rw [if_neg h, if_neg h, zero_mul]

/-- `∑_{(ξ',T) : N₀(ξ') = P} J(ξ',T) X(ξ',T)`, i.e. `E[X ; P]`. -/
def markedJointCondSum (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E)
    (X : MarkedBankSample B R V → ℝ) : ℝ :=
  ∑ x, if markedBaseEdges net x.1 = P then markedJointWeight net emb x * X x else 0

/-- Conditional expectation given `P` (zero if `P` has probability zero). -/
def markedJointCondExp (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E)
    (X : MarkedBankSample B R V → ℝ) : ℝ :=
  markedJointCondSum net emb P X / markedJointCondSum net emb P (fun _ => 1)

theorem markedJoint_condSum_product (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E)
    (F : MarkedAuxiliary B R → ℝ) (G : BankState V → ℝ) :
    markedJointCondSum net emb P (fun x => F x.1 * G x.2) =
      (∑ θ, if markedBaseEdges net θ = P then markedAuxiliaryWeight θ * F θ else 0) *
        (∑ σ, inputBankKernel net emb P σ * G σ) := by
  unfold markedJointCondSum
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  apply Finset.sum_congr rfl
  intro σ _
  have hf := markedJoint_factorization net emb P θ σ
  dsimp only
  by_cases h : markedBaseEdges net θ = P
  · rw [if_pos h, if_pos h] at hf
    rw [if_pos h, if_pos h, hf, inputBankKernel]
    ring
  · rw [if_neg h, if_neg h, zero_mul]

/-- **Paper 1, Lemma B.3(c), conditional independence** (finite-sum, cross-multiplied
form).  For every function `F` of `ξ'` and `G` of `T`,
`E[F G ; P] · P(P) = E[F ; P] · E[G ; P]`, where `E[X ; P]` is the sum of the joint
weight times `X` over `{N₀(ξ') = P}`. -/
theorem markedJoint_conditional_independence (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E)
    (F : MarkedAuxiliary B R → ℝ) (G : BankState V → ℝ) :
    markedJointCondSum net emb P (fun x => F x.1 * G x.2) *
        markedJointCondSum net emb P (fun _ => 1) =
      markedJointCondSum net emb P (fun x => F x.1) *
        markedJointCondSum net emb P (fun x => G x.2) := by
  have h1 := markedJoint_condSum_product net emb P F G
  have h2 := markedJoint_condSum_product net emb P (fun _ => 1) (fun _ => 1)
  have h3 := markedJoint_condSum_product net emb P F (fun _ => 1)
  have h4 := markedJoint_condSum_product net emb P (fun _ => 1) G
  simp only [mul_one, one_mul] at h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- **Paper 1, Lemma B.3(c), conditional independence** (conditional-expectation form):
`E[F(ξ') G(T) | P] = E[F(ξ') | P] · E[G(T) | P]`. -/
theorem markedJoint_conditional_expectation_factor (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E)
    (F : MarkedAuxiliary B R → ℝ) (G : BankState V → ℝ) :
    markedJointCondExp net emb P (fun x => F x.1 * G x.2) =
      markedJointCondExp net emb P (fun x => F x.1) *
        markedJointCondExp net emb P (fun x => G x.2) := by
  unfold markedJointCondExp
  have h := markedJoint_conditional_independence net emb P F G
  rcases eq_or_ne (markedJointCondSum net emb P (fun _ => 1)) 0 with hM | hM
  · simp [hM]
  · rw [div_mul_div_comm, div_eq_div_iff hM (mul_ne_zero hM hM), ← mul_assoc, h]

/-- **Paper 1, Lemma B.3(c), conditional law of `ξ'`**: given `P`, the law of `ξ'` is
proportional to `w(ξ') 1{N₀(ξ') = P}` (the `T`-marginal of the restricted joint weight). -/
theorem markedJoint_conditional_auxiliary_law [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (P : Finset E) (θ : MarkedAuxiliary B R) :
    ∑ σ : BankState V, (if markedBaseEdges net θ = P then markedJointWeight net emb (θ, σ) else 0) =
      if markedBaseEdges net θ = P then markedAuxiliaryWeight θ else 0 := by
  by_cases h : markedBaseEdges net θ = P
  · simp only [h, if_true]
    exact markedJoint_auxiliary_marginal net emb θ
  · simp [h]

/-- **Paper 1, Lemma B.3(c), conditional law of `T`**: summing the restricted joint weight
over `ξ'` gives `P(N₀ = P) · |𝔐(V)|⁻¹ ∏_i κ_i(T; P)`. -/
theorem markedJoint_conditional_bank_law (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (P : Finset E) (σ : BankState V) :
    ∑ θ : MarkedAuxiliary B R,
        (if markedBaseEdges net θ = P then markedJointWeight net emb (θ, σ) else 0) =
      observationMass markedAuxiliaryWeight (markedBaseEdges net) P *
        (uniformBankWeight σ * ∏ i, completionKappa (inputColumnData net emb P) i σ) := by
  rw [Finset.sum_congr rfl (fun θ _ => markedJoint_factorization net emb P θ σ),
    ← Finset.sum_mul]
  rfl

/-- The probability of `{N₀(ξ') = P}` under the joint law is `P(N₀(ξ) = P)` under `w`. -/
theorem markedJoint_condSum_one [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (P : Finset E) :
    markedJointCondSum net emb P (fun _ => 1) =
      observationMass markedAuxiliaryWeight (markedBaseEdges net) P := by
  have h := markedJoint_condSum_product net emb P (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at h
  rw [h, (inputBankKernel_probability net emb P).2, mul_one]
  rfl

/-! ### Formula (4) conditional on `(P, ξ')` and on `P` -/

theorem markedJoint_bank_event_given_aux (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (A : BankState V → Prop) [DecidablePred A] :
    ∑ σ, markedJointWeight net emb (θ, σ) * (if A σ then 1 else 0) =
      markedAuxiliaryWeight θ *
        markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ A := by
  unfold markedJointWeight markedBankEventMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  dsimp only
  by_cases h : A σ
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h]
    ring

theorem bool_finset_cases_of_not_mem (S : Finset Bool) (t : Bool) (ht : t ∉ S) :
    S = ∅ ∨ S = {!t} := by
  by_cases h : (!t) ∈ S
  · right
    ext u
    cases u <;> cases t <;> simp_all
  · left
    ext u
    cases u <;> cases t <;> simp_all

/-- **Paper 1, Lemma B.4 = formula (4), conditional on `(P, ξ')`.**  Let `e` be a physical
edge of block `i = source e` whose row and column are free in `P = N₀(ξ')`.  Then
`|P_i| ≤ 1` and, with `d = |V| - 1`,
`P(e ∈ T, ξ') = w(ξ') · (1/d) (1 + 1{|P_i| = 1}/(d - 2))`. -/
theorem markedInput_formula4_given_aux [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (e : E)
    (hrow : ∀ f ∈ markedBaseEdges net θ, net.row f ≠ net.row e)
    (hcol : ∀ f ∈ markedBaseEdges net θ, net.source f = net.source e →
      net.column f ≠ net.column e) :
    ((markedBaseEdges net θ).filter (fun f => net.source f = net.source e)).card ≤ 1 ∧
      ∑ σ, markedJointWeight net emb (θ, σ) *
          (if e ∈ markedBankEdges net emb σ then 1 else 0) =
        markedAuxiliaryWeight θ * (1 / ((Fintype.card V : ℝ) - 1) *
          (1 + (if ((markedBaseEdges net θ).filter
              (fun f => net.source f = net.source e)).card = 1 then 1 else 0) /
            ((Fintype.card V : ℝ) - 3))) := by
  have hcolE : boolColumn (columnBool (net.column e)) = net.column e :=
    inputColumn_roundtrip _
  have ht0 : columnBool (net.column e) ∉ markedOccupied net θ (net.source e) := by
    intro ht
    obtain ⟨f, hf, hfs, hfc⟩ := (inputBase_occupied_iff net θ _ _).1 ht
    exact hcol f hf hfs (hfc.trans hcolE)
  have hfilter : (markedBaseEdges net θ).filter (fun f => net.source f = net.source e) =
      (markedOccupied net θ (net.source e)).image (canonicalEdge net θ.1 (net.source e)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hf, hfs⟩
      refine ⟨columnBool (net.column f), ?_, ?_⟩
      · exact (inputBase_occupied_iff net θ _ _).2
          ⟨f, hf, hfs, (inputColumn_roundtrip _).symm⟩
      · exact (inputBase_edge_eq net θ f hf _ _ hfs (inputColumn_roundtrip _).symm).symm
    · rintro ⟨t, ht, rfl⟩
      exact ⟨inputBase_canonical_mem net θ _ t ht, (canonicalEdge_spec net θ.1 _ t).1⟩
  have hcard : ((markedBaseEdges net θ).filter (fun f => net.source f = net.source e)).card =
      (markedOccupied net θ (net.source e)).card := by
    rw [hfilter]
    apply Finset.card_image_of_injective
    intro t u h
    exact boolColumn_injective ((canonicalEdge_spec net θ.1 _ t).2.2.symm.trans
      ((congrArg net.column h).trans (canonicalEdge_spec net θ.1 _ u).2.2))
  have hevent : (fun σ : BankState V => e ∈ markedBankEdges net emb σ) =
      (fun σ => bankPartner σ (emb.rowVertex (net.row e)) =
        (markedOwnedColumnData net emb θ).column (net.source e, columnBool (net.column e))) := by
    funext σ
    simp only [markedBankEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have ha : ∀ j c, emb.rowVertex (net.row e) ≠ (markedOwnedColumnData net emb θ).column (j, c) :=
    fun j c => emb.disjoint _ j c
  rw [markedJoint_bank_event_given_aux net emb θ (fun σ => e ∈ markedBankEdges net emb σ),
    hevent, hcard]
  rcases bool_finset_cases_of_not_mem _ _ ht0 with hocc | hocc
  · refine ⟨by rw [hocc]; simp, ?_⟩
    rw [markedBank_hit_empty (markedOwnedColumnData net emb θ) (net.source e)
      (columnBool (net.column e)) (emb.rowVertex (net.row e)) hocc ha, hocc]
    simp
  · have hmem : (!columnBool (net.column e)) ∈ markedOccupied net θ (net.source e) := by
      rw [hocc]
      exact Finset.mem_singleton_self _
    have har : emb.rowVertex (net.row e) ≠
        (markedOwnedColumnData net emb θ).row (net.source e) (!columnBool (net.column e)) := by
      intro h
      exact hrow _ (inputBase_canonical_mem net θ _ _ hmem) (emb.rowVertex.injective h).symm
    have h := markedBank_hit_singleton (markedOwnedColumnData net emb θ) (net.source e)
      (!columnBool (net.column e)) (emb.rowVertex (net.row e)) hocc har ha
    rw [Bool.not_not] at h
    refine ⟨by rw [hocc]; simp, ?_⟩
    rw [h, hocc, Finset.card_singleton, if_pos rfl, ← one_div_mul_one_div]
    ring

/-- **Paper 1, Lemma B.4 = formula (4), conditional on `P`.**  If the row and the column
of the physical edge `e` (block `i = source e`) are free in `P`, then
`E[1{e ∈ T} ; P] = P(P) · (1/d)(1 + 1{|P_i| = 1}/(d - 2))`, `d = |V| - 1`; together with
`markedInput_formula4_given_aux` this gives `P(e ∈ T | P, ξ') = P(e ∈ T | P)`. -/
theorem markedInput_formula4_given_P [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (P : Finset E) (e : E)
    (hrow : ∀ f ∈ P, net.row f ≠ net.row e)
    (hcol : ∀ f ∈ P, net.source f = net.source e → net.column f ≠ net.column e) :
    markedJointCondSum net emb P (fun x => if e ∈ markedBankEdges net emb x.2 then 1 else 0) =
      markedJointCondSum net emb P (fun _ => 1) * (1 / ((Fintype.card V : ℝ) - 1) *
        (1 + (if (P.filter (fun f => net.source f = net.source e)).card = 1 then 1 else 0) /
          ((Fintype.card V : ℝ) - 3))) := by
  have hsplit : ∀ f : MarkedBankSample B R V → ℝ,
      ∑ x, f x = ∑ θ : MarkedAuxiliary B R, ∑ σ : BankState V, f (θ, σ) :=
    fun f => Fintype.sum_prod_type f
  unfold markedJointCondSum
  rw [Finset.sum_mul, hsplit, hsplit]
  apply Finset.sum_congr rfl
  intro θ _
  by_cases h : markedBaseEdges net θ = P
  · have hr : ∀ f ∈ markedBaseEdges net θ, net.row f ≠ net.row e := by rw [h]; exact hrow
    have hc : ∀ f ∈ markedBaseEdges net θ, net.source f = net.source e →
        net.column f ≠ net.column e := by rw [h]; exact hcol
    have h4 := (markedInput_formula4_given_aux net emb θ e hr hc).2
    have hm := markedJoint_auxiliary_marginal net emb θ
    simp only [h, if_true, mul_one]
    rw [← Finset.sum_mul, h4, hm, h]
  · simp [h]

end PoissonReserve.R019
