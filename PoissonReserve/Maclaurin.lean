module

public import PoissonReserve.BankScalar

/-!
# Finite Maclaurin inequality by exact mean transfers

A transfer between entries on opposite sides of their common mean puts one
entry exactly at the mean, preserves the sum, and increases every elementary
coefficient. The number of entries off the mean strictly decreases, so the
equalization proof is finite and does not assume a maximizer or Maclaurin.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve

open scoped BigOperators

variable {ι : Type*}

def elementaryPolynomial (s : Finset ι) (x : ι → ℝ) : Polynomial ℝ :=
  ∏ i ∈ s, (1 + Polynomial.C (x i) * Polynomial.X)

def elementaryCoefficient (s : Finset ι) (x : ι → ℝ) (h : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard h, monomial t x

theorem elementaryCoefficient_eq_coeff (s : Finset ι) (x : ι → ℝ) (h : ℕ) :
    elementaryCoefficient s x h = (elementaryPolynomial s x).coeff h := by
  exact (generatingProduct_coeff s x h).symm

theorem elementaryPolynomial_congr (s : Finset ι) (x y : ι → ℝ)
    (hxy : ∀ i ∈ s, x i = y i) : elementaryPolynomial s x = elementaryPolynomial s y := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [hxy i hi]

theorem elementaryCoefficient_congr (s : Finset ι) (x y : ι → ℝ) (h : ℕ)
    (hxy : ∀ i ∈ s, x i = y i) : elementaryCoefficient s x h = elementaryCoefficient s y h := by
  rw [elementaryCoefficient_eq_coeff, elementaryCoefficient_eq_coeff,
    elementaryPolynomial_congr s x y hxy]

theorem elementaryCoefficient_nonneg (s : Finset ι) (x : ι → ℝ) (h : ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : 0 ≤ elementaryCoefficient s x h := by
  apply Finset.sum_nonneg
  intro t ht
  exact Finset.prod_nonneg fun i hi => hx i ((Finset.mem_powersetCard.mp ht).1 hi)

theorem elementaryCoefficient_above_card (s : Finset ι) (x : ι → ℝ) (h : ℕ)
    (hh : s.card < h) : elementaryCoefficient s x h = 0 := by
  simp [elementaryCoefficient, Finset.powersetCard_eq_empty.mpr hh]

theorem elementaryCoefficient_constant (s : Finset ι) (a : ℝ) (h : ℕ) :
    elementaryCoefficient s (fun _ => a) h = (s.card.choose h : ℝ) * a ^ h := by
  unfold elementaryCoefficient
  calc
    (∑ t ∈ s.powersetCard h, monomial t (fun _ => a)) =
        ∑ _t ∈ s.powersetCard h, a ^ h := by
      apply Finset.sum_congr rfl
      intro t ht
      simp [monomial, (Finset.mem_powersetCard.mp ht).2]
    _ = _ := by simp [Finset.card_powersetCard]

variable [DecidableEq ι]

/-- Set `i` to `a` and move its surplus into `j`. -/
def meanTransfer (x : ι → ℝ) (a : ℝ) (i j k : ι) : ℝ :=
  x k + (if k = i then a - x i else 0) - (if k = j then a - x i else 0)

def offMean (s : Finset ι) (x : ι → ℝ) (a : ℝ) : Finset ι :=
  s.filter (fun i => x i ≠ a)

theorem meanTransfer_left (x : ι → ℝ) (a : ℝ) {i j : ι} (hij : i ≠ j) :
    meanTransfer x a i j i = a := by
  calc
    meanTransfer x a i j i = x i + (a - x i) := by simp [meanTransfer, hij]
    _ = a := by ring

theorem meanTransfer_right (x : ι → ℝ) (a : ℝ) {i j : ι} (hij : i ≠ j) :
    meanTransfer x a i j j = x i + x j - a := by
  calc
    meanTransfer x a i j j = x j - (a - x i) := by simp [meanTransfer, Ne.symm hij]
    _ = _ := by ring

theorem meanTransfer_away (x : ι → ℝ) (a : ℝ) {i j k : ι}
    (hki : k ≠ i) (hkj : k ≠ j) : meanTransfer x a i j k = x k := by
  simp [meanTransfer, hki, hkj]

theorem meanTransfer_sum (s : Finset ι) (x : ι → ℝ) (a : ℝ) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) :
    ∑ k ∈ s, meanTransfer x a i j k = ∑ k ∈ s, x k := by
  simp [meanTransfer, Finset.sum_sub_distrib, Finset.sum_add_distrib, hi, hj]

theorem meanTransfer_nonneg (s : Finset ι) (x : ι → ℝ) (a : ℝ) {i j : ι}
    (hij : i ≠ j) (ha : 0 ≤ a) (hai : a ≤ x i)
    (hx : ∀ k ∈ s, 0 ≤ x k) : ∀ k ∈ s, 0 ≤ meanTransfer x a i j k := by
  intro k hk
  by_cases hki : k = i
  · subst k
    rw [meanTransfer_left x a hij]
    exact ha
  by_cases hkj : k = j
  · subst k
    rw [meanTransfer_right x a hij]
    have := hx j hk
    linarith
  · rw [meanTransfer_away x a hki hkj]
    exact hx k hk

theorem meanTransfer_offMean_subset (s : Finset ι) (x : ι → ℝ) (a : ℝ) {i j : ι}
    (hij : i ≠ j) (hja : x j < a) :
    offMean s (meanTransfer x a i j) a ⊆ (offMean s x a).erase i := by
  intro k hk
  obtain ⟨hks, hkbad⟩ := Finset.mem_filter.mp hk
  have hki : k ≠ i := by
    intro h
    subst k
    exact hkbad (meanTransfer_left x a hij)
  refine Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨hks, ?_⟩⟩
  by_cases hkj : k = j
  · subst k
    exact ne_of_lt hja
  · rw [meanTransfer_away x a hki hkj] at hkbad
    exact hkbad

theorem elementaryPolynomial_split_pair (s : Finset ι) (x : ι → ℝ) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    elementaryPolynomial s x =
      (1 + Polynomial.C (x i) * Polynomial.X) *
        (1 + Polynomial.C (x j) * Polynomial.X) * elementaryPolynomial ((s.erase i).erase j) x := by
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  unfold elementaryPolynomial
  rw [← Finset.mul_prod_erase s _ hi, ← Finset.mul_prod_erase (s.erase i) _ hj']
  ring

theorem meanTransfer_polynomial (s : Finset ι) (x : ι → ℝ) (a : ℝ) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    elementaryPolynomial s (meanTransfer x a i j) = elementaryPolynomial s x +
      Polynomial.C ((x i - a) * (a - x j)) *
        (elementaryPolynomial ((s.erase i).erase j) x * Polynomial.X ^ 2) := by
  have hrest : elementaryPolynomial ((s.erase i).erase j) (meanTransfer x a i j) =
      elementaryPolynomial ((s.erase i).erase j) x := by
    apply elementaryPolynomial_congr
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact meanTransfer_away x a hki hkj
  rw [elementaryPolynomial_split_pair s (meanTransfer x a i j) hi hj hij,
    elementaryPolynomial_split_pair s x hi hj hij, meanTransfer_left x a hij,
    meanTransfer_right x a hij, hrest]
  simp only [map_mul, map_sub, map_add]
  ring

theorem meanTransfer_coefficient_le (s : Finset ι) (x : ι → ℝ) (a : ℝ) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hai : a ≤ x i) (hja : x j ≤ a)
    (hx : ∀ k ∈ s, 0 ≤ x k) (h : ℕ) :
    elementaryCoefficient s x h ≤ elementaryCoefficient s (meanTransfer x a i j) h := by
  rw [elementaryCoefficient_eq_coeff, elementaryCoefficient_eq_coeff,
    meanTransfer_polynomial s x a hi hj hij, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  apply le_add_of_nonneg_right
  apply mul_nonneg (mul_nonneg (sub_nonneg.mpr hai) (sub_nonneg.mpr hja))
  split_ifs
  · rw [← elementaryCoefficient_eq_coeff]
    exact elementaryCoefficient_nonneg _ x _ fun k hk =>
      hx k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
  · exact le_rfl

omit [DecidableEq ι] in
theorem exists_straddling_mean (s : Finset ι) (x : ι → ℝ) (a : ℝ)
    (hsum : ∑ i ∈ s, x i = (s.card : ℝ) * a)
    (hbad : ∃ i ∈ s, x i ≠ a) :
    ∃ i ∈ s, ∃ j ∈ s, a < x i ∧ x j < a := by
  have hconst : (∑ _i ∈ s, a) = (s.card : ℝ) * a := by simp
  have habove : ∃ i ∈ s, a < x i := by
    by_contra h
    push Not at h
    obtain ⟨i, hi, hia⟩ := hbad
    have hlt := Finset.sum_lt_sum h ⟨i, hi, lt_of_le_of_ne (h i hi) hia⟩
    rw [hsum, hconst] at hlt
    exact (lt_irrefl _) hlt
  have hbelow : ∃ j ∈ s, x j < a := by
    by_contra h
    push Not at h
    obtain ⟨i, hi, hia⟩ := hbad
    have hlt := Finset.sum_lt_sum h ⟨i, hi, lt_of_le_of_ne (h i hi) (Ne.symm hia)⟩
    rw [hsum, hconst] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨i, hi, hai⟩ := habove
  obtain ⟨j, hj, hja⟩ := hbelow
  exact ⟨i, hi, j, hj, hai, hja⟩

theorem elementaryCoefficient_le_constant_of_sum (s : Finset ι) (x : ι → ℝ)
    (a : ℝ) (h : ℕ) (ha : 0 ≤ a) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hsum : ∑ i ∈ s, x i = (s.card : ℝ) * a) :
    elementaryCoefficient s x h ≤ elementaryCoefficient s (fun _ => a) h := by
  suffices aux : ∀ n (z : ι → ℝ), (offMean s z a).card = n →
      (∀ i ∈ s, 0 ≤ z i) → (∑ i ∈ s, z i = (s.card : ℝ) * a) →
      elementaryCoefficient s z h ≤ elementaryCoefficient s (fun _ => a) h by
    exact aux _ x rfl hx hsum
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz hznonneg hzsum
    by_cases heq : ∀ i ∈ s, z i = a
    · exact le_of_eq (elementaryCoefficient_congr s z (fun _ => a) h heq)
    · push Not at heq
      obtain ⟨i, hi, j, hj, hai, hja⟩ := exists_straddling_mean s z a hzsum heq
      have hij : i ≠ j := by intro he; subst j; linarith
      have hiBad : i ∈ offMean s z a := Finset.mem_filter.mpr ⟨hi, ne_of_gt hai⟩
      have hcard : (offMean s (meanTransfer z a i j) a).card < n := by
        calc
          _ ≤ ((offMean s z a).erase i).card :=
            Finset.card_le_card (meanTransfer_offMean_subset s z a hij hja)
          _ < (offMean s z a).card := Finset.card_erase_lt_of_mem hiBad
          _ = n := hz
      have hnext := ih _ hcard (meanTransfer z a i j) rfl
        (meanTransfer_nonneg s z a hij ha hai.le hznonneg)
        (by rw [meanTransfer_sum s z a hi hj, hzsum])
      exact (meanTransfer_coefficient_le s z a hi hj hij hai.le hja.le hznonneg h).trans hnext

/-- Maclaurin for every finite support, with the empty mean interpreted as zero. -/
theorem maclaurin_finset (s : Finset ι) (x : ι → ℝ) (h : ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    elementaryCoefficient s x h ≤
      (s.card.choose h : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ h := by
  have ha : 0 ≤ (∑ i ∈ s, x i) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg hx) (Nat.cast_nonneg _)
  have hsum : (∑ i ∈ s, x i) = (s.card : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) := by
    by_cases hs : s.card = 0
    · have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
      simp [hs0]
    · have hs0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
      field_simp
  have hbound := elementaryCoefficient_le_constant_of_sum s x
    ((∑ i ∈ s, x i) / (s.card : ℝ)) h ha hx hsum
  rw [elementaryCoefficient_constant] at hbound
  exact hbound

end PoissonReserve
