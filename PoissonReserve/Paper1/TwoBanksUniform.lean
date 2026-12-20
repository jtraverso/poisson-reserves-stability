module

public import PoissonReserve.Paper1.TwoBanksLaw
public import Mathlib.Data.Nat.Choose.Cast

/-!
# P9, two banks: rank one, uniform reserve and its optimality

* `rankOne_reserve`, `twoBank_rank_one`: for `s = 1` (any `d ≥ 1`, including `s = d = 1`) the
  output is one edge; `J₀ = 1`, `J₁ = Λ`, `J_j = 0` for `j ≥ 2`, so every reserve holds up to
  the physical rank one.
* `twoBank_marginal_private`, `twoBank_marginal_bank`: the marginals `p_{i,0}` and `p_{i,b}/d`.
* `twoBank_typeBlind_profile`: `j! J_j ≤ Λ^j C_j(1/s) R_d(j)` with `R_d(j) = d^j/(d)_j`.
* `twoBank_uniform_reserve`: for `1 ≤ s ≤ d`, the reserve `γ₀ = (d-s)/(s(d-1))` up to rank `s`.
* `twoBank_diagonal_coeff`, `twoBank_uniform_optimal`: if every row uses a common bank with
  positive probability, equal-marginal diagonal activities attain `C_j(1/s) R_d(j)` in every
  degree; in degree two this is `1 - γ₀`, so no larger reserve holds.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1.TwoBanks

/-! ## Bank factors -/

theorem bankRatio_zero (d : ℕ) : bankRatio d 0 = 1 := by simp [bankRatio]

theorem bankRatio_eq_prod {d k : ℕ} (hk : k ≤ d) :
    bankRatio d k = ∏ a ∈ range k, ((d : ℝ) / ((d : ℝ) - a)) := by
  rw [bankRatio, ← real_falling_product d k hk, prod_div_distrib, prod_const, card_range]

theorem bankRatio_succ {d k : ℕ} (hk : k < d) :
    bankRatio d (k + 1) = bankRatio d k * ((d : ℝ) / ((d : ℝ) - k)) := by
  rw [bankRatio_eq_prod hk, bankRatio_eq_prod hk.le, prod_range_succ]

theorem bankRatio_one {d : ℕ} (hd : 1 ≤ d) : bankRatio d 1 = 1 := by
  rw [bankRatio_succ (by omega), bankRatio_zero]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp [this]

theorem bankStep_ge_one {d k : ℕ} (hk : k < d) : 1 ≤ (d : ℝ) / ((d : ℝ) - k) := by
  have hpos : (0 : ℝ) < (d : ℝ) - k := by
    have : (k : ℝ) < d := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hpos]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

theorem bankRatio_mono {d k k' : ℕ} (hkk : k ≤ k') (hk' : k' ≤ d) :
    bankRatio d k ≤ bankRatio d k' := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [bankRatio_succ (by omega)]
    calc bankRatio d k ≤ bankRatio d m := ih (by omega)
      _ = bankRatio d m * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (bankStep_ge_one (by omega)) (bankRatio_nonneg d m)

theorem bankStep_mono {d k k' : ℕ} (hkk : k ≤ k') (hk' : k' < d) :
    (d : ℝ) / ((d : ℝ) - k) ≤ (d : ℝ) / ((d : ℝ) - k') := by
  have hpos : (0 : ℝ) < (d : ℝ) - k' := by
    have : (k' : ℝ) < d := by exact_mod_cast hk'
    linarith
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast hkk
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) hpos (by linarith)

theorem bankRatio_mul_le {d k₁ k₂ : ℕ} (h : k₁ + k₂ ≤ d) :
    bankRatio d k₁ * bankRatio d k₂ ≤ bankRatio d (k₁ + k₂) := by
  induction k₂ with
  | zero => simp [bankRatio_zero]
  | succ m ih =>
    rw [bankRatio_succ (by omega), ← add_assoc, bankRatio_succ (by omega), ← mul_assoc]
    exact mul_le_mul (ih (by omega)) (bankStep_mono (by omega) (by push_cast; omega))
      (div_nonneg (Nat.cast_nonneg _) (by
        have : ((m : ℕ) : ℝ) < d := by exact_mod_cast (by omega : m < d)
        linarith)) (bankRatio_nonneg _ _)

/-- Two nonempty banks lose at least one step against a single bank. -/
theorem bankRatio_mul_le_pred {d k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (h : k₁ + k₂ ≤ d) :
    bankRatio d k₁ * bankRatio d k₂ ≤ bankRatio d (k₁ + k₂ - 1) := by
  induction k₂, h2 using Nat.le_induction with
  | base =>
    rw [bankRatio_one (by omega), mul_one, Nat.add_sub_cancel]
  | succ m hm ih =>
    rw [bankRatio_succ (by omega), ← mul_assoc,
      show k₁ + (m + 1) - 1 = (k₁ + m - 1) + 1 by omega, bankRatio_succ (by omega)]
    exact mul_le_mul (ih (by omega)) (bankStep_mono (by omega) (by omega))
      (div_nonneg (Nat.cast_nonneg _) (by
        have : ((m : ℕ) : ℝ) < d := by exact_mod_cast (by omega : m < d)
        linarith)) (bankRatio_nonneg _ _)

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

theorem typeSlice_bank_card_le (τ : R → Option (Fin 2)) (A : Finset R) :
    (typeSlice τ A (some 0)).card + (typeSlice τ A (some 1)).card ≤ A.card := by
  have hdis : Disjoint (typeSlice τ A (some 0)) (typeSlice τ A (some 1)) := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    have e0 := (mem_filter.mp h0).2
    have e1 := (mem_filter.mp h1).2
    rw [e0] at e1
    exact absurd (Option.some.inj e1) (by decide)
  rw [← card_union_of_disjoint hdis]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem typeFactor_le (τ : R → Option (Fin 2)) (A : Finset R) {d : ℕ} (hA : A.card ≤ d) :
    typeFactor d τ A ≤ bankRatio d A.card := by
  rw [typeFactor, Fin.prod_univ_two]
  have h := typeSlice_bank_card_le τ A
  exact (bankRatio_mul_le (by omega)).trans (bankRatio_mono h hA)

theorem typeFactor_nonneg (d : ℕ) (τ : R → Option (Fin 2)) (A : Finset R) :
    0 ≤ typeFactor d τ A :=
  prod_nonneg fun b _ => bankRatio_nonneg _ _

theorem rowIntensity_nonneg {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    {a : Edge R C → ℝ} (ha : ∀ e, 0 ≤ a e) (i : R) : 0 ≤ rowIntensity p a i :=
  sum_nonneg fun t _ => mul_nonneg (hp.1 i t) (rowMass_nonneg ha i t)

/-! ## Type-blind profile -/

theorem coeff_le_bank_elementary {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    {a : Edge R C → ℝ} (ha : ∀ e, 0 ≤ a e) (hsd : Fintype.card R ≤ Fintype.card C) (j : ℕ) :
    (generatingPolynomial (weight p) output a).coeff j ≤
      bankRatio (Fintype.card C) j * elementaryCoefficient univ (rowIntensity p a) j := by
  refine (coeff_le_types hp ha hsd j).trans ?_
  rw [elementaryCoefficient, mul_sum]
  refine sum_le_sum fun A hA => ?_
  have hcard : A.card = j := (mem_powersetCard.mp hA).2
  have hAd : A.card ≤ Fintype.card C := (card_le_univ A).trans hsd
  calc ∑ τ, typeMass p τ * (typeFactor (Fintype.card C) τ A * ∏ i ∈ A, rowMass a i (τ i))
      ≤ ∑ τ, typeMass p τ * (bankRatio (Fintype.card C) j * ∏ i ∈ A, rowMass a i (τ i)) := by
        refine sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (typeMass_nonneg hp τ)
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => rowMass_nonneg ha i _)
        rw [← hcard]
        exact typeFactor_le τ A hAd
    _ = bankRatio (Fintype.card C) j * ∑ τ, typeMass p τ * ∏ i ∈ A, rowMass a i (τ i) := by
        rw [mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        ring
    _ = _ := by
        rw [typeMass_sum_mul_prod hp]
        rfl

/-- `C(s,j) (Λ/s)^j = Λ^j/j! · C_j(1/s)`. -/
theorem choose_mul_pow_eq (s j : ℕ) (hj : j ≤ s) (hs : 0 < s) (L : ℝ) :
    (s.choose j : ℝ) * (L / s) ^ j = L ^ j / (j.factorial : ℝ) * degreeProfile (1 / s) j := by
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hfac : ∀ a ∈ range j, (1 - (a : ℝ) * (1 / s)) = ((s : ℝ) - a) / s := by
    intro a _
    field_simp
  have hprof : degreeProfile (1 / s) j = (s.descFactorial j : ℝ) / (s : ℝ) ^ j := by
    rw [degreeProfile, prod_congr rfl hfac, prod_div_distrib, prod_const, card_range,
      real_falling_product s j hj]
  rw [hprof, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_pow]
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

/-- Type-blind profile: `j! J_j ≤ Λ^j C_j(1/s) R_d(j)`. -/
theorem twoBank_typeBlind_profile {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hsd : Fintype.card R ≤ Fintype.card C) (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (j : ℕ) (hj : j ≤ Fintype.card R) :
    (generatingPolynomial (weight p) output a).coeff j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        (degreeProfile (1 / Fintype.card R) j * bankRatio (Fintype.card C) j) := by
  rcases Nat.eq_zero_or_pos (Fintype.card R) with hs0 | hs
  · have hj0 : j = 0 := by omega
    subst hj0
    rw [generatingPolynomial_coeff_zero _ _ (weight_probability hp hsd)]
    simp [degreeProfile_zero, bankRatio_zero]
  refine (coeff_le_bank_elementary hp ha hsd j).trans ?_
  have hmac := maclaurin_finset (univ : Finset R) (rowIntensity p a) j
    (fun i _ => rowIntensity_nonneg hp ha i)
  rw [card_univ, ← lawIntensity_eq hp hsd, choose_mul_pow_eq _ _ hj hs] at hmac
  calc bankRatio (Fintype.card C) j * elementaryCoefficient univ (rowIntensity p a) j
      ≤ bankRatio (Fintype.card C) j * (lawIntensity (weight p) output a ^ j /
          (j.factorial : ℝ) * degreeProfile (1 / Fintype.card R) j) :=
        mul_le_mul_of_nonneg_left hmac (bankRatio_nonneg _ _)
    _ = _ := by ring

/-! ## The uniform reserve -/

/-- `γ₀ = (d - s)/(s (d - 1))`. -/
def uniformReserve (s d : ℕ) : ℝ := ((d : ℝ) - s) / ((s : ℝ) * ((d : ℝ) - 1))

theorem uniform_factor_le {s d a : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) (ha : a < s) :
    (1 - (a : ℝ) * (1 / s)) * ((d : ℝ) / ((d : ℝ) - a)) ≤ 1 - (a : ℝ) * uniformReserve s d := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    simp [this]
  have hsR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    linarith
  have hda : (0 : ℝ) < (d : ℝ) - a := by
    have : (a : ℝ) < d := by exact_mod_cast (by omega : a < d)
    linarith
  have key : (1 - (a : ℝ) * (1 / s)) * ((d : ℝ) / ((d : ℝ) - a)) =
      1 - (a : ℝ) * uniformReserve s d -
        (a : ℝ) * ((d : ℝ) - s) * ((a : ℝ) - 1) / ((s : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - a)) := by
    unfold uniformReserve
    field_simp
    ring
  have hnn : 0 ≤ (a : ℝ) * ((d : ℝ) - s) * ((a : ℝ) - 1) /
      ((s : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - a)) := by
    have h1 : (0 : ℝ) ≤ (d : ℝ) - s := by
      have : (s : ℝ) ≤ d := by exact_mod_cast hsd
      linarith
    have h2 : (0 : ℝ) ≤ (a : ℝ) - 1 := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast hpos
      linarith
    positivity
  linarith

/-- `C_j(1/s) R_d(j) ≤ C_j(γ₀)` factor by factor. -/
theorem uniform_profile_le {s d j : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) (hj : j ≤ s) :
    degreeProfile (1 / s) j * bankRatio d j ≤ degreeProfile (uniformReserve s d) j := by
  rw [degreeProfile, degreeProfile, bankRatio_eq_prod (hj.trans hsd), ← prod_mul_distrib]
  refine prod_le_prod₀ (fun a ha => ?_) (fun a ha => ?_)
  · have ha' : a < j := mem_range.mp ha
    have h1 : 0 ≤ 1 - (a : ℝ) * (1 / s) := by
      have hsR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      have : (a : ℝ) < s := by exact_mod_cast (by omega : a < s)
      rw [mul_one_div, sub_nonneg, div_le_one hsR]
      linarith
    have h2 : 0 ≤ (d : ℝ) / ((d : ℝ) - a) := by
      have : (a : ℝ) < d := by exact_mod_cast (by omega : a < d)
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    exact mul_nonneg h1 h2
  · exact uniform_factor_le hs hsd (by have := mem_range.mp ha; omega)

/-- **P9, uniform reserve.** For `1 ≤ s ≤ d` the two-bank law has reserve
`γ₀ = (d - s)/(s (d - 1))` through its physical rank `s`. -/
theorem twoBank_uniform_reserve {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : 1 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C) :
    FactorialReserve (weight p : Sample R C → ℝ) output
      (uniformReserve (Fintype.card R) (Fintype.card C)) (Fintype.card R) := by
  refine ⟨weight_probability hp hsd, fun a ha j hj => ?_, fun a j hj => ?_⟩
  · refine (twoBank_typeBlind_profile hp hsd a ha j hj).trans ?_
    refine mul_le_mul_of_nonneg_left (uniform_profile_le hs hsd hj) ?_
    exact div_nonneg (pow_nonneg (lawIntensity_nonneg _ _ (weight_probability hp hsd).1 a ha) j)
      (Nat.cast_nonneg _)
  · rw [generatingPolynomial_coeff]
    exact homogeneousMoment_above_rank _ _ (Fintype.card R) j
      (fun ω _ => (output_card ω).le) hj a

/-! ## Rank one -/

/-- Any finite law whose outputs have at most one edge has every reserve through rank one. -/
theorem rankOne_reserve {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω]
    {μ : Ω → ℝ} {M : Ω → Finset ι} (hμ : probabilityWeights μ)
    (hM : ∀ ω, (M ω).card ≤ 1) (γ : ℝ) : FactorialReserve μ M γ 1 := by
  refine ⟨hμ, fun w _ j hj => ?_, fun w j hj => ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with h | h
    · subst h
      rw [generatingPolynomial_coeff_zero μ M hμ]
      simp [degreeProfile_zero]
    · subst h
      rw [generatingPolynomial_coeff_one]
      simp [degreeProfile_one, lawIntensity]
  · rw [generatingPolynomial_coeff]
    exact homogeneousMoment_above_rank μ M 1 j (fun ω _ => hM ω) hj w

/-- **P9, `s = 1`.** One row (any bank size `d ≥ 1`, including `s = d = 1`): the profile up to
the physical rank one holds for every reserve `γ`. -/
theorem twoBank_rank_one {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : Fintype.card R = 1) (hd : 1 ≤ Fintype.card C) (γ : ℝ) :
    FactorialReserve (weight p : Sample R C → ℝ) output γ 1 :=
  rankOne_reserve (weight_probability hp (by omega)) (fun ω => by rw [output_card, hs]) γ

/-- The exact low coefficients for `s = 1`: `J₀ = 1`, `J₁ = Λ`, `J_j = 0` for `j ≥ 2`. -/
theorem twoBank_rank_one_coeffs {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : Fintype.card R = 1) (hd : 1 ≤ Fintype.card C) (a : Edge R C → ℝ) :
    (generatingPolynomial (weight p) output a).coeff 0 = 1 ∧
    (generatingPolynomial (weight p) output a).coeff 1 = lawIntensity (weight p) output a ∧
    ∀ j, 2 ≤ j → (generatingPolynomial (weight p) output a).coeff j = 0 := by
  refine ⟨generatingPolynomial_coeff_zero _ _ (weight_probability hp (by omega)) a,
    by rw [generatingPolynomial_coeff_one]; rfl, fun j hj => ?_⟩
  rw [generatingPolynomial_coeff]
  exact homogeneousMoment_above_rank _ _ 1 j (fun ω _ => by rw [output_card, hs]) hj a

/-! ## Marginals -/

theorem twoBank_marginal_private {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hsd : Fintype.card R ≤ Fintype.card C) (i : R) :
    marginalMass (weight p : Sample R C → ℝ) output (i, none) = p i none := by
  have h := lawIntensity_indicator (weight p : Sample R C → ℝ) output {(i, none)}
  rw [sum_singleton, lawIntensity_eq hp hsd] at h
  rw [← h]
  simp [rowIntensity, rowMass, indicator, Fintype.sum_option]

theorem twoBank_marginal_bank {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hsd : Fintype.card R ≤ Fintype.card C) (i : R) (b : Fin 2) (c : C) :
    marginalMass (weight p : Sample R C → ℝ) output (i, some (b, c)) =
      p i (some b) / Fintype.card C := by
  have h := lawIntensity_indicator (weight p : Sample R C → ℝ) output {(i, some (b, c))}
  rw [sum_singleton, lawIntensity_eq hp hsd] at h
  rw [← h]
  have key : ∀ x, rowIntensity p (indicator {(i, some (b, c))}) x =
      if x = i then p i (some b) / Fintype.card C else 0 := by
    intro x
    simp only [rowIntensity, rowMass, Fintype.sum_option, indicator, mem_singleton]
    rw [Fintype.sum_eq_single b]
    · rw [Fintype.sum_eq_single c]
      · by_cases hx : x = i
        · subst hx
          simp [div_eq_mul_inv]
        · simp [hx]
      · intro c' hc'
        simp [hc']
    · intro b' hb'
      simp [hb']
  simp_rw [key]
  simp

/-! ## Optimality of the uniform reserve -/

/-- Equal-marginal activities on the diagonal edges `(i, b₀, ι₀ i)` of a common bank. -/
def diagonalActivity (p : R → Option (Fin 2) → ℝ) (b₀ : Fin 2) (ι₀ : R ↪ C) : Edge R C → ℝ
  | (_, none) => 0
  | (i, some (b, c)) => if b = b₀ ∧ c = ι₀ i then (Fintype.card C : ℝ) / p i (some b₀) else 0

theorem diagonalActivity_rowEdge (p : R → Option (Fin 2) → ℝ) (b₀ : Fin 2) (ι₀ : R ↪ C)
    (ω : Sample R C) (i : R) :
    diagonalActivity p b₀ ι₀ (rowEdge ω i) = (Fintype.card C : ℝ) / p i (some b₀) *
      ((if ω.1 i = some b₀ then 1 else 0) * (if ω.2 b₀ i = ι₀ i then 1 else 0)) := by
  rcases ω with ⟨τ, σ⟩
  rcases h : τ i with _ | b
  · simp [rowEdge, h, diagonalActivity]
  · by_cases hb : b = b₀
    · subst hb
      by_cases hc : σ b i = ι₀ i <;> simp [rowEdge, h, diagonalActivity, hc]
    · simp [rowEdge, h, diagonalActivity, hb]

/-- The diagonal activities attain the type-blind profile in every degree. -/
theorem twoBank_diagonal_coeff {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hsd : Fintype.card R ≤ Fintype.card C) (b₀ : Fin 2) (hpos : ∀ i, 0 < p i (some b₀))
    (ι₀ : R ↪ C) (j : ℕ) :
    (generatingPolynomial (weight p) output (diagonalActivity p b₀ ι₀)).coeff j =
      ((Fintype.card R).choose j : ℝ) * bankRatio (Fintype.card C) j := by
  rw [coeff_rowForm]
  have hterm : ∀ A ∈ (univ : Finset R).powersetCard j,
      ∑ ω : Sample R C, weight p ω * ∏ i ∈ A, diagonalActivity p b₀ ι₀ (rowEdge ω i) =
        bankRatio (Fintype.card C) j := by
    intro A hA
    have hcard : A.card = j := (mem_powersetCard.mp hA).2
    have hAd : A.card ≤ Fintype.card C := (card_le_univ A).trans hsd
    simp_rw [diagonalActivity_rowEdge, prod_mul_distrib]
    set K := ∏ i ∈ A, (Fintype.card C : ℝ) / p i (some b₀)
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (τ : R → Option (Fin 2)) (σ : Fin 2 → (R ↪ C)),
        weight p (τ, σ) * (K * ((∏ i ∈ A, if τ i = some b₀ then (1 : ℝ) else 0) *
          ∏ i ∈ A, if σ b₀ i = ι₀ i then (1 : ℝ) else 0)) =
        K * (typeMass p τ * ∏ i ∈ A, if τ i = some b₀ then (1 : ℝ) else 0) *
          ∏ b : Fin 2, (injMass R C *
            if b = b₀ then ∏ i ∈ A, (if σ b i = ι₀ i then (1 : ℝ) else 0) else 1) := by
      intro τ σ
      rw [prod_mul_distrib, Fintype.prod_ite_eq']
      simp only [weight]
      ring
    simp_rw [hsplit, ← mul_sum, ← sum_mul]
    rw [← Fintype.prod_sum (fun (b : Fin 2) (σ' : R ↪ C) => injMass R C *
      if b = b₀ then ∏ i ∈ A, (if σ' i = ι₀ i then (1 : ℝ) else 0) else 1)]
    have hbank : ∀ b : Fin 2, ∑ σ' : R ↪ C, (injMass R C *
        if b = b₀ then ∏ i ∈ A, (if σ' i = ι₀ i then (1 : ℝ) else 0) else 1) =
        if b = b₀ then injMass R C * ((agreeSet A ι₀).card : ℝ) else 1 := by
      intro b
      split_ifs
      · rw [← mul_sum, bank_sum_indicator]
      · simpa using injMass_sum (R := R) (C := C) hsd
    simp_rw [hbank]
    rw [Fintype.prod_ite_eq', ← mul_sum,
      typeMass_sum_mul_prod hp A (fun _ t => if t = some b₀ then (1 : ℝ) else 0)]
    have hN := agreeSet_card A (fun i => ι₀ i) (fun x _ y _ h => ι₀.injective h)
    have hS := descFactorial_pos_real (R := R) (C := C) hsd
    have hD : (0 : ℝ) < ((Fintype.card C).descFactorial A.card : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hAd)
    have hNR : ((agreeSet A (fun i => ι₀ i)).card : ℝ) *
        ((Fintype.card C).descFactorial A.card : ℝ) =
        ((Fintype.card C).descFactorial (Fintype.card R) : ℝ) := by exact_mod_cast hN
    have hp1 : ∏ i ∈ A, ∑ t, p i t * (if t = some b₀ then (1 : ℝ) else 0) =
        ∏ i ∈ A, p i (some b₀) := by
      refine prod_congr rfl fun i _ => ?_
      simp
    rw [hp1]
    have hKp : K * ∏ i ∈ A, p i (some b₀) = (Fintype.card C : ℝ) ^ A.card := by
      rw [← prod_mul_distrib, ← prod_const]
      refine prod_congr rfl fun i _ => ?_
      have := (hpos i).ne'
      field_simp
    rw [hKp, bankRatio, injMass, ← hcard]
    have hN0 : ((agreeSet A (fun i => ι₀ i)).card : ℝ) =
        ((Fintype.card C).descFactorial (Fintype.card R) : ℝ) /
          ((Fintype.card C).descFactorial A.card : ℝ) := by
      rw [← hNR]
      field_simp
    rw [hN0]
    field_simp
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

theorem twoBank_diagonal_intensity {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hsd : Fintype.card R ≤ Fintype.card C) (b₀ : Fin 2) (hpos : ∀ i, 0 < p i (some b₀))
    (ι₀ : R ↪ C) :
    lawIntensity (weight p : Sample R C → ℝ) output (diagonalActivity p b₀ ι₀) =
      Fintype.card R := by
  rw [lawIntensity_eq hp hsd]
  have hrow : ∀ i, rowIntensity p (diagonalActivity p b₀ ι₀) i = 1 := by
    intro i
    have hd : (Fintype.card C : ℝ) ≠ 0 := by
      have : 0 < Fintype.card C := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨i⟩) hsd
      exact_mod_cast this.ne'
    have hp0 := (hpos i).ne'
    simp only [rowIntensity, rowMass, Fintype.sum_option, diagonalActivity, mul_zero, zero_add]
    rw [Fintype.sum_eq_single b₀]
    · simp only [true_and]
      rw [Fintype.sum_ite_eq']
      field_simp
    · intro b hb
      simp [hb]
  simp [hrow]

/-- **P9, optimality of `γ₀`.** If every row uses the bank `b₀` with positive probability, then
no reserve larger than `γ₀` holds in degree two (for `2 ≤ s ≤ d`). -/
theorem twoBank_uniform_optimal {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : 2 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C) (b₀ : Fin 2)
    (hpos : ∀ i, 0 < p i (some b₀)) {γ : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (h : FactorialReserve (weight p : Sample R C → ℝ) output γ r) :
    γ ≤ uniformReserve (Fintype.card R) (Fintype.card C) := by
  have hemb : Nonempty (R ↪ C) := Function.Embedding.nonempty_of_card_le hsd
  obtain ⟨ι₀⟩ := hemb
  have hpro := h.profile (diagonalActivity p b₀ ι₀) (by
    rintro ⟨i, _ | ⟨b, c⟩⟩
    · exact le_rfl
    · simp only [diagonalActivity]
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg _) (hpos i).le
      · exact le_rfl) 2 hr
  rw [twoBank_diagonal_coeff hp hsd b₀ hpos ι₀, twoBank_diagonal_intensity hp hsd b₀ hpos ι₀,
    bankRatio_eq_prod (by omega), Nat.cast_choose_two ℝ] at hpro
  set s : ℝ := (Fintype.card R : ℝ) with hsdef
  set d : ℝ := (Fintype.card C : ℝ) with hddef
  have hs2 : (2 : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast hs
  have hds : s ≤ d := by rw [hsdef, hddef]; exact_mod_cast hsd
  have hd1 : 0 < d - 1 := by linarith
  have hd0 : 0 < d := by linarith
  have e1 : ∏ a ∈ range 2, (d / (d - (a : ℝ))) = d / (d - 1) := by
    simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one, sub_zero, one_mul]
    rw [div_self hd0.ne', one_mul]
  have e2 : degreeProfile γ 2 = 1 - γ := by
    simp [degreeProfile, prod_range_succ]
  rw [e1, e2] at hpro
  norm_num at hpro
  have h4 : s * (s - 1) / 2 * (d / (d - 1)) = s * ((s - 1) * d) / (2 * (d - 1)) := by
    field_simp
  rw [h4, div_le_iff₀ (by positivity)] at hpro
  unfold uniformReserve
  rw [← hsdef, ← hddef, le_div_iff₀ (by positivity)]
  have h5 : s * ((s - 1) * d - s * (1 - γ) * (d - 1)) ≤ 0 := by nlinarith [hpro]
  have h6 : (s - 1) * d - s * (1 - γ) * (d - 1) ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < s * ((s - 1) * d - s * (1 - γ) * (d - 1)) := mul_pos (by linarith) hc
    linarith
  nlinarith [h6]

end PoissonReserve.Paper1.TwoBanks
