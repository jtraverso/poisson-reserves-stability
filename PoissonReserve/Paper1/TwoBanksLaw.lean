module

public import PoissonReserve.Paper1.TwoBanksCount

/-!
# P9, two banks: the law and its coefficients

Rows `R` (`s = |R|`), one private column per row and two disjoint banks with columns `C`
(`d = |C|`). Each row has an independent type `none` (private) or `some b` (bank `b`) with
probabilities `p i t`; each bank draws an independent uniform injection `R ↪ C`. A row of type
`none` takes its private edge `(i, none)`; a row of type `some b` takes `(i, some (b, σ_b i))`.

The coefficient of degree `j` is written as a sum over row sets `A` and types `τ`, and the
bank lemma bounds every term by `D(τ, A) ∏_{i ∈ A} m_i(τ i)`, where `m_i` are the row masses
and `D` is the product of the two bank factors `d^k/(d)_k`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1.TwoBanks

/-- Edges: `(i, none)` is the private column of row `i`; `(i, some (b, c))` is column `c` of
bank `b`. -/
abbrev Edge (R C : Type*) := R × Option (Fin 2 × C)

/-- A sample: the row types and one injection per bank. -/
abbrev Sample (R C : Type*) := (R → Option (Fin 2)) × (Fin 2 → (R ↪ C))

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- The edge used by row `i`. -/
def rowEdge (ω : Sample R C) (i : R) : Edge R C := (i, (ω.1 i).map fun b => (b, ω.2 b i))

theorem rowEdge_injective (ω : Sample R C) : Function.Injective (rowEdge ω) :=
  fun _ _ h => congrArg Prod.fst h

def rowEdgeEmb (ω : Sample R C) : R ↪ Edge R C := ⟨rowEdge ω, rowEdge_injective ω⟩

/-- The output matching: one edge per row. -/
def output (ω : Sample R C) : Finset (Edge R C) := univ.map (rowEdgeEmb ω)

theorem output_card (ω : Sample R C) : (output ω).card = Fintype.card R := by
  simp [output]

/-- Admissible type probabilities, fixed before the activities. -/
def TypeLaw (p : R → Option (Fin 2) → ℝ) : Prop := (∀ i t, 0 ≤ p i t) ∧ ∀ i, ∑ t, p i t = 1

def typeMass (p : R → Option (Fin 2) → ℝ) (τ : R → Option (Fin 2)) : ℝ := ∏ i, p i (τ i)

variable (R C) in
/-- Mass of one injection. -/
def injMass : ℝ := ((Fintype.card C).descFactorial (Fintype.card R) : ℝ)⁻¹

/-- The two-bank law. -/
def weight (p : R → Option (Fin 2) → ℝ) (ω : Sample R C) : ℝ :=
  typeMass p ω.1 * ∏ _b : Fin 2, injMass R C

theorem typeMass_nonneg {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) (τ : R → Option (Fin 2)) :
    0 ≤ typeMass p τ :=
  prod_nonneg fun i _ => hp.1 i (τ i)

theorem typeMass_sum_mul_prod {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) (A : Finset R)
    (g : R → Option (Fin 2) → ℝ) :
    ∑ τ, typeMass p τ * ∏ i ∈ A, g i (τ i) = ∏ i ∈ A, ∑ t, p i t * g i t := by
  have h1 : ∀ τ : R → Option (Fin 2), typeMass p τ * ∏ i ∈ A, g i (τ i) =
      ∏ i, (p i (τ i) * if i ∈ A then g i (τ i) else 1) := by
    intro τ
    rw [prod_mul_distrib, prod_ite_mem_eq]
    rfl
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i t => p i t * if i ∈ A then g i t else 1),
    ← prod_ite_mem_eq A (fun i => ∑ t, p i t * g i t)]
  refine prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · simp [hp.2 i]

theorem typeMass_sum {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) :
    ∑ τ, typeMass p τ = 1 := by
  simpa using typeMass_sum_mul_prod hp ∅ (fun _ _ => 1)

theorem descFactorial_pos_real (hsd : Fintype.card R ≤ Fintype.card C) :
    (0 : ℝ) < ((Fintype.card C).descFactorial (Fintype.card R) : ℝ) :=
  Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hsd)

theorem injMass_sum (hsd : Fintype.card R ≤ Fintype.card C) :
    ∑ _σ : R ↪ C, injMass R C = 1 := by
  rw [sum_const, card_univ, Fintype.card_embedding_eq, nsmul_eq_mul, injMass]
  exact mul_inv_cancel₀ (descFactorial_pos_real hsd).ne'

theorem weight_probability {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hsd : Fintype.card R ≤ Fintype.card C) :
    probabilityWeights (weight p : Sample R C → ℝ) := by
  refine ⟨fun ω => mul_nonneg (typeMass_nonneg hp _)
    (prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [weight, ← mul_sum]
  rw [← (Fintype.prod_sum (fun (_ : Fin 2) (_ : R ↪ C) => injMass R C)), injMass_sum hsd]
  simp [typeMass_sum hp]

/-- The coefficient of degree `j` as a sum over row sets. -/
theorem coeff_rowForm (p : R → Option (Fin 2) → ℝ) (a : Edge R C → ℝ) (j : ℕ) :
    (generatingPolynomial (weight p) output a).coeff j =
      ∑ A ∈ (univ : Finset R).powersetCard j,
        ∑ ω : Sample R C, weight p ω * ∏ i ∈ A, a (rowEdge ω i) := by
  rw [generatingPolynomial_coeff]
  unfold homogeneousMoment
  have hin : ∀ ω : Sample R C, ∑ S ∈ (output ω).powersetCard j, monomial S a =
      ∑ A ∈ (univ : Finset R).powersetCard j, ∏ i ∈ A, a (rowEdge ω i) := by
    intro ω
    rw [output, powersetCard_map, sum_map]
    refine sum_congr rfl fun A _ => ?_
    simp [monomial, rowEdgeEmb]
  simp_rw [hin, mul_sum]
  exact sum_comm

/-- Rows of `A` with type `t`. -/
def typeSlice (τ : R → Option (Fin 2)) (A : Finset R) (t : Option (Fin 2)) : Finset R :=
  A.filter fun i => τ i = t

/-- One bank: the injection average of the product over the rows of that bank. -/
def bankTerm (a : Edge R C → ℝ) (B : Finset R) (b : Fin 2) : ℝ :=
  injMass R C * ∑ σ : R ↪ C, ∏ i ∈ B, a (i, some (b, σ i))

theorem prod_rowEdge_split (τ : R → Option (Fin 2)) (σ : Fin 2 → (R ↪ C)) (A : Finset R)
    (a : Edge R C → ℝ) :
    ∏ i ∈ A, a (rowEdge (τ, σ) i) = (∏ i ∈ typeSlice τ A none, a (i, none)) *
      ∏ b, ∏ i ∈ typeSlice τ A (some b), a (i, some (b, σ b i)) := by
  rw [← prod_fiberwise A τ (fun i => a (rowEdge (τ, σ) i)), Fintype.prod_option]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have := (mem_filter.mp hi).2
    simp [rowEdge, this]
  · refine prod_congr rfl fun b _ => prod_congr rfl fun i hi => ?_
    have := (mem_filter.mp hi).2
    simp [rowEdge, this]

theorem sum_injections_rowEdge (τ : R → Option (Fin 2)) (A : Finset R) (a : Edge R C → ℝ) :
    ∑ σ : Fin 2 → (R ↪ C), (∏ _b : Fin 2, injMass R C) * ∏ i ∈ A, a (rowEdge (τ, σ) i) =
      (∏ i ∈ typeSlice τ A none, a (i, none)) * ∏ b, bankTerm a (typeSlice τ A (some b)) b := by
  simp_rw [prod_rowEdge_split]
  set F : Fin 2 → (R ↪ C) → ℝ := fun b σ' =>
    injMass R C * ∏ i ∈ typeSlice τ A (some b), a (i, some (b, σ' i)) with hF
  have h1 : ∀ σ : Fin 2 → (R ↪ C), (∏ _b : Fin 2, injMass R C) *
      ((∏ i ∈ typeSlice τ A none, a (i, none)) *
        ∏ b, ∏ i ∈ typeSlice τ A (some b), a (i, some (b, σ b i))) =
      (∏ i ∈ typeSlice τ A none, a (i, none)) * ∏ b, F b (σ b) := by
    intro σ
    simp only [hF, prod_mul_distrib]
    ring
  simp_rw [h1]
  rw [← mul_sum, ← Fintype.prod_sum F]
  simp [hF, bankTerm, mul_sum]

/-- The coefficient of degree `j`, bank by bank. -/
theorem coeff_bankForm (p : R → Option (Fin 2) → ℝ) (a : Edge R C → ℝ) (j : ℕ) :
    (generatingPolynomial (weight p) output a).coeff j =
      ∑ A ∈ (univ : Finset R).powersetCard j, ∑ τ, typeMass p τ *
        ((∏ i ∈ typeSlice τ A none, a (i, none)) *
          ∏ b, bankTerm a (typeSlice τ A (some b)) b) := by
  rw [coeff_rowForm]
  refine sum_congr rfl fun A _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun τ _ => ?_
  rw [← sum_injections_rowEdge, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [weight]
  ring

/-- Row masses: the private activity, or the bank activity averaged over the `d` columns. -/
def rowMass (a : Edge R C → ℝ) (i : R) : Option (Fin 2) → ℝ
  | none => a (i, none)
  | some b => (∑ c, a (i, some (b, c))) / Fintype.card C

/-- Row intensity `W_i = ∑_t p_{i,t} m_i(t)`. -/
def rowIntensity (p : R → Option (Fin 2) → ℝ) (a : Edge R C → ℝ) (i : R) : ℝ :=
  ∑ t, p i t * rowMass a i t

/-- Bank factor `d^k/(d)_k`. -/
def bankRatio (d k : ℕ) : ℝ := (d : ℝ) ^ k / (d.descFactorial k : ℝ)

/-- `D(τ, A)`: product of the two bank factors. -/
def typeFactor (d : ℕ) (τ : R → Option (Fin 2)) (A : Finset R) : ℝ :=
  ∏ b : Fin 2, bankRatio d (typeSlice τ A (some b)).card

theorem rowMass_nonneg {a : Edge R C → ℝ} (ha : ∀ e, 0 ≤ a e) (i : R) (t : Option (Fin 2)) :
    0 ≤ rowMass a i t := by
  cases t with
  | none => exact ha _
  | some b => exact div_nonneg (sum_nonneg fun c _ => ha _) (Nat.cast_nonneg _)

theorem bankTerm_nonneg {a : Edge R C → ℝ} (ha : ∀ e, 0 ≤ a e) (B : Finset R) (b : Fin 2) :
    0 ≤ bankTerm a B b :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg fun σ _ => prod_nonneg fun i _ => ha _)

theorem bankRatio_nonneg (d k : ℕ) : 0 ≤ bankRatio d k :=
  div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

theorem rowProduct_split (τ : R → Option (Fin 2)) (A : Finset R) (a : Edge R C → ℝ) :
    ∏ i ∈ A, rowMass a i (τ i) = (∏ i ∈ typeSlice τ A none, a (i, none)) *
      ∏ b, ∏ i ∈ typeSlice τ A (some b), rowMass a i (some b) := by
  rw [← prod_fiberwise A τ (fun i => rowMass a i (τ i)), Fintype.prod_option]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have := (mem_filter.mp hi).2
    simp [rowMass, this]
  · refine prod_congr rfl fun b _ => prod_congr rfl fun i hi => ?_
    have := (mem_filter.mp hi).2
    simp [this]

/-- The bank lemma for one bank of the law. -/
theorem bankTerm_le {a : Edge R C → ℝ} (ha : ∀ e, 0 ≤ a e)
    (hsd : Fintype.card R ≤ Fintype.card C) (B : Finset R) (b : Fin 2) :
    bankTerm a B b ≤ bankRatio (Fintype.card C) B.card * ∏ i ∈ B, rowMass a i (some b) := by
  have hk : B.card ≤ Fintype.card C := (card_le_univ B).trans hsd
  have hD : (0 : ℝ) < ((Fintype.card C).descFactorial B.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
  have hS := descFactorial_pos_real hsd
  have h := bank_sum_le (fun i c => a (i, some (b, c))) (fun i c => ha _) B
  have hpow : ((Fintype.card C : ℝ)) ^ B.card ≠ 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card C) with h0 | h0
    · have : B.card = 0 := by omega
      rw [this, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr h0.ne')
  simp only [bankTerm, injMass, bankRatio, rowMass]
  rw [prod_div_distrib, prod_const]
  set S := ∑ σ : R ↪ C, ∏ i ∈ B, a (i, some (b, σ i))
  set P := ∏ i ∈ B, ∑ c, a (i, some (b, c))
  calc ((Fintype.card C).descFactorial (Fintype.card R) : ℝ)⁻¹ * S
      = S * ((Fintype.card C).descFactorial B.card : ℝ) /
          (((Fintype.card C).descFactorial (Fintype.card R) : ℝ) *
            ((Fintype.card C).descFactorial B.card : ℝ)) := by
        field_simp
    _ ≤ ((Fintype.card C).descFactorial (Fintype.card R) : ℝ) * P /
          (((Fintype.card C).descFactorial (Fintype.card R) : ℝ) *
            ((Fintype.card C).descFactorial B.card : ℝ)) :=
        div_le_div_of_nonneg_right h (mul_pos hS hD).le
    _ = _ := by
        field_simp

theorem bankTerm_empty (a : Edge R C → ℝ) (hsd : Fintype.card R ≤ Fintype.card C) (b : Fin 2) :
    bankTerm a ∅ b = 1 := by
  simp only [bankTerm, prod_empty]
  rw [mul_comm, sum_mul]
  simpa using injMass_sum (R := R) (C := C) hsd

theorem bankTerm_singleton (a : Edge R C → ℝ) (hsd : Fintype.card R ≤ Fintype.card C)
    (i : R) (b : Fin 2) : bankTerm a {i} b = rowMass a i (some b) := by
  have hd : 0 < Fintype.card C := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨i⟩) hsd
  have hS := descFactorial_pos_real hsd
  have hcount : ∀ c : C, ((agreeSet {i} (fun _ => c)).card : ℝ) * (Fintype.card C : ℝ) =
      ((Fintype.card C).descFactorial (Fintype.card R) : ℝ) := by
    intro c
    have := agreeSet_card ({i} : Finset R) (fun _ => c) (by simp)
    rw [card_singleton, Nat.descFactorial_one] at this
    exact_mod_cast this
  have hfib : ∑ σ : R ↪ C, a (i, some (b, σ i)) =
      ∑ c, a (i, some (b, c)) * ((agreeSet {i} (fun _ => c)).card : ℝ) := by
    rw [← sum_fiberwise univ (fun σ : R ↪ C => σ i)]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    have hset : univ.filter (fun σ : R ↪ C => σ i = c) = agreeSet {i} (fun _ => c) := by
      ext σ
      simp [agreeSet]
    rw [hset]
    refine sum_congr rfl fun σ hσ => ?_
    rw [mem_agreeSet] at hσ
    rw [hσ i (mem_singleton_self i)]
  simp only [bankTerm, prod_singleton, rowMass, injMass]
  rw [hfib, mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  have hdR : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hc := hcount c
  have hN : ((agreeSet {i} (fun _ => c)).card : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact hS.ne' hc.symm
  rw [← hc]
  field_simp

theorem bankTerm_subset_singleton (a : Edge R C → ℝ) (hsd : Fintype.card R ≤ Fintype.card C)
    {B : Finset R} {i : R} (hB : B ⊆ {i}) (b : Fin 2) :
    bankTerm a B b = ∏ k ∈ B, rowMass a k (some b) := by
  rcases subset_singleton_iff.mp hB with h | h
  · subst h
    simp [bankTerm_empty a hsd]
  · subst h
    simp [bankTerm_singleton a hsd]

/-- Every term of the coefficient is bounded by the bank factor times the row masses. -/
theorem coeff_le_types {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) {a : Edge R C → ℝ}
    (ha : ∀ e, 0 ≤ a e) (hsd : Fintype.card R ≤ Fintype.card C) (j : ℕ) :
    (generatingPolynomial (weight p) output a).coeff j ≤
      ∑ A ∈ (univ : Finset R).powersetCard j, ∑ τ, typeMass p τ *
        (typeFactor (Fintype.card C) τ A * ∏ i ∈ A, rowMass a i (τ i)) := by
  rw [coeff_bankForm]
  refine sum_le_sum fun A _ => sum_le_sum fun τ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (typeMass_nonneg hp τ)
  rw [rowProduct_split, typeFactor]
  have hP0 : 0 ≤ ∏ i ∈ typeSlice τ A none, a (i, none) := prod_nonneg fun i _ => ha _
  calc (∏ i ∈ typeSlice τ A none, a (i, none)) * ∏ b, bankTerm a (typeSlice τ A (some b)) b
      ≤ (∏ i ∈ typeSlice τ A none, a (i, none)) *
          ∏ b, (bankRatio (Fintype.card C) (typeSlice τ A (some b)).card *
            ∏ i ∈ typeSlice τ A (some b), rowMass a i (some b)) := by
        refine mul_le_mul_of_nonneg_left ?_ hP0
        exact prod_le_prod₀ (fun b _ => bankTerm_nonneg ha _ b)
          (fun b _ => bankTerm_le ha hsd _ b)
    _ = _ := by
        rw [prod_mul_distrib]
        ring

/-- The intensity of the law is the sum of the row intensities. -/
theorem lawIntensity_eq {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hsd : Fintype.card R ≤ Fintype.card C) (a : Edge R C → ℝ) :
    lawIntensity (weight p) output a = ∑ i, rowIntensity p a i := by
  have h1 : lawIntensity (weight p) output a =
      (generatingPolynomial (weight p) output a).coeff 1 := by
    rw [generatingPolynomial_coeff_one]
    rfl
  rw [h1, coeff_bankForm, powersetCard_one, sum_map]
  refine sum_congr rfl fun i _ => ?_
  have hterm : ∀ τ : R → Option (Fin 2),
      (∏ k ∈ typeSlice τ {i} none, a (k, none)) *
        ∏ b, bankTerm a (typeSlice τ {i} (some b)) b = ∏ k ∈ ({i} : Finset R), rowMass a k (τ k) := by
    intro τ
    rw [rowProduct_split]
    congr 1
    refine prod_congr rfl fun b _ => ?_
    exact bankTerm_subset_singleton a hsd (filter_subset _ _) b
  simp only [Function.Embedding.coeFn_mk]
  simp_rw [hterm]
  rw [typeMass_sum_mul_prod hp]
  simp [rowIntensity]

end PoissonReserve.Paper1.TwoBanks
