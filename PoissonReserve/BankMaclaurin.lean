module

public import PoissonReserve.Maclaurin

/-!
# Maclaurin to the physical bank coefficient

The bank comparison is derived from the finite Maclaurin theorem and exact
factorial identities. The physical coefficient has an explicit zero tail;
denominators are evaluated only up to the actual support cardinality.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve

open scoped BigOperators

theorem real_falling_product (k h : ℕ) (hh : h ≤ k) :
    (∏ ell ∈ Finset.range h, ((k : ℝ) - ell)) = (k.descFactorial h : ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_sub (by omega)]
    ring

theorem equalized_bank_coefficient (d m : ℝ) (k h : ℕ)
    (hk : 0 < k) (hh : h ≤ k) (hd : 2 * (k : ℝ) < d) :
    (k.choose h : ℝ) * (m / (k : ℝ)) ^ h / bankDenominator d h =
      bankKappa d k h * (m / d) ^ h / (h.factorial : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hd0 : d ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hD : bankDenominator d h ≠ 0 := ne_of_gt (bankDenominator_pos d k h hh hd)
  have hf : (h.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero h
  rw [bankKappa_falling_quotient d k h hh, real_falling_product k h hh,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  simp only [div_pow]
  field_simp

variable {ι : Type*} [DecidableEq ι]

/-- The finite-range physical comparison in B.15, derived rather than assumed. -/
theorem maclaurin_bank_quotient (s : Finset ι) (x : ι → ℝ) (d : ℝ) (h : ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hh : h ≤ s.card) (hd : 2 * (s.card : ℝ) < d) :
    elementaryCoefficient s x h / bankDenominator d h ≤
      bankKappa d s.card h * ((∑ i ∈ s, x i) / d) ^ h / (h.factorial : ℝ) := by
  by_cases hs : s.card = 0
  · have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
    have hh0 : h = 0 := by omega
    subst s
    subst h
    simp [elementaryCoefficient, monomial, bankDenominator, bankKappa]
  · have hk : 0 < s.card := Nat.pos_of_ne_zero hs
    calc
      _ ≤ (s.card.choose h : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ h /
          bankDenominator d h :=
        div_le_div_of_nonneg_right (maclaurin_finset s x h hx)
          (bankDenominator_pos d s.card h hh hd).le
      _ = _ := equalized_bank_coefficient d (∑ i ∈ s, x i) s.card h hk hh hd

def bankElementaryCoeff (s : Finset ι) (x : ι → ℝ) (d : ℝ) (h : ℕ) : ℝ :=
  if h ≤ s.card then elementaryCoefficient s x h / bankDenominator d h else 0

omit [DecidableEq ι] in
theorem bankElementaryCoeff_above_card (s : Finset ι) (x : ι → ℝ) (d : ℝ) (h : ℕ)
    (hh : s.card < h) : bankElementaryCoeff s x d h = 0 := by
  simp [bankElementaryCoeff, Nat.not_le_of_lt hh]

omit [DecidableEq ι] in
theorem bankElementaryCoeff_nonneg (s : Finset ι) (x : ι → ℝ) (d : ℝ) (h : ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hd : 2 * (s.card : ℝ) < d) :
    0 ≤ bankElementaryCoeff s x d h := by
  unfold bankElementaryCoeff
  split_ifs with hh
  · exact div_nonneg (elementaryCoefficient_nonneg s x h hx)
      (bankDenominator_pos d s.card h hh hd).le
  · exact le_rfl

theorem bankElementaryCoeff_le_kappa (s : Finset ι) (x : ι → ℝ) (d : ℝ) (h : ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hd : 2 * (s.card : ℝ) < d) :
    bankElementaryCoeff s x d h ≤
      bankKappa d s.card h * ((∑ i ∈ s, x i) / d) ^ h / (h.factorial : ℝ) := by
  by_cases hh : h ≤ s.card
  · rw [bankElementaryCoeff, ite_eq_left hh]
    exact maclaurin_bank_quotient s x d h hx hh hd
  · rw [bankElementaryCoeff, ite_eq_right hh,
      bankKappa_above_rank d s.card h (Nat.lt_of_not_ge hh)]
    simp

theorem bankElementaryCoeff_rank_bound (s : Finset ι) (x : ι → ℝ) (d : ℝ)
    (nu h : ℕ) (hnu : 0 < nu) (hrank : s.card ≤ nu)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hd : 2 * (nu : ℝ) < d) :
    bankElementaryCoeff s x d h ≤
      bankKappa d nu h * ((∑ i ∈ s, x i) / d) ^ h / (h.factorial : ℝ) := by
  have hcard : (s.card : ℝ) ≤ nu := by exact_mod_cast hrank
  have hds : 2 * (s.card : ℝ) < d := by linarith
  have hdpos : 0 < d := by have := Nat.cast_nonneg (α := ℝ) nu; linarith
  have hweight : 0 ≤ ((∑ i ∈ s, x i) / d) ^ h :=
    pow_nonneg (div_nonneg (Finset.sum_nonneg hx) hdpos.le) h
  have hkap : bankKappa d s.card h ≤ bankKappa d nu h := by
    by_cases hs : s.card = 0
    · by_cases hh : h = 0
      · subst h
        simp [bankKappa_zero]
      · rw [bankKappa_above_rank d s.card h (by omega)]
        exact bankKappa_nonneg d nu hnu hd h
    · exact bankKappa_mono_rank d s.card nu (Nat.pos_of_ne_zero hs) hrank hd h
  exact (bankElementaryCoeff_le_kappa s x d h hx hds).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkap hweight) (Nat.cast_nonneg _))

end PoissonReserve
