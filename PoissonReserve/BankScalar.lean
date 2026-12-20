module

public import PoissonReserve.FiniteLaw
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp

/-!
# Explicit bank factors and scalar coefficient majorants

The bank sequence is constructed from its actual finite product, with a zero
tail. Its reserve is derived from those factors. The binomial transform below
is an algebraic finite recurrence, not an assumed probabilistic inequality.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve

open scoped BigOperators

def bankFactor (d : ℝ) (k ell : ℕ) : ℝ :=
  d * ((k : ℝ) - ell) / ((k : ℝ) * (d - 2 * ell))

def bankKappa (d : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => if h < k then bankKappa d k h * bankFactor d k h else 0

theorem bankFactor_nonneg_le_one (d : ℝ) (k ell : ℕ)
    (hk : 0 < k) (hell : ell ≤ k) (hd : 2 * (k : ℝ) < d) :
    0 ≤ bankFactor d k ell ∧ bankFactor d k ell ≤ 1 := by
  exact rank_factor_nonneg_le_one k d ell (by exact_mod_cast hk)
    (Nat.cast_nonneg ell) (by exact_mod_cast hell) hd

theorem bankFactor_zero (d : ℝ) (k : ℕ)
    (hk : 0 < k) (hd : 2 * (k : ℝ) < d) : bankFactor d k 0 = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hd0 : d ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  simp [bankFactor, mul_comm, hk0, hd0]

theorem bankKappa_zero (d : ℝ) (k : ℕ) : bankKappa d k 0 = 1 := rfl

theorem bankKappa_one (d : ℝ) (k : ℕ)
    (hk : 0 < k) (hd : 2 * (k : ℝ) < d) : bankKappa d k 1 = 1 := by
  simp [bankKappa, hk, bankFactor_zero d k hk hd]

theorem bankKappa_above_rank (d : ℝ) (k h : ℕ) (hh : k < h) :
    bankKappa d k h = 0 := by
  cases h with
  | zero => omega
  | succ h => simp [bankKappa, show ¬ h < k by omega]

theorem bankKappa_product (d : ℝ) (k h : ℕ) (hh : h ≤ k) :
    bankKappa d k h = ∏ ell ∈ Finset.range h, bankFactor d k ell := by
  induction h with
  | zero => simp [bankKappa]
  | succ h ih =>
    rw [bankKappa, ite_eq_left (by omega), ih (by omega), Finset.prod_range_succ]

theorem bankKappa_nonneg (d : ℝ) (k : ℕ)
    (hk : 0 < k) (hd : 2 * (k : ℝ) < d) (h : ℕ) : 0 ≤ bankKappa d k h := by
  induction h with
  | zero => simp [bankKappa]
  | succ h ih =>
    rw [bankKappa]
    split_ifs with hh
    · exact mul_nonneg ih (bankFactor_nonneg_le_one d k h hk hh.le hd).1
    · exact le_rfl

theorem bankKappa_succ_le (d : ℝ) (k : ℕ)
    (hk : 0 < k) (hd : 2 * (k : ℝ) < d) (h : ℕ) :
    bankKappa d k (h + 1) ≤ bankKappa d k h := by
  rw [bankKappa]
  split_ifs with hh
  · exact mul_le_of_le_one_right (bankKappa_nonneg d k hk hd h)
      (bankFactor_nonneg_le_one d k h hk hh.le hd).2
  · exact bankKappa_nonneg d k hk hd h

theorem bankKappa_antitone (d : ℝ) (k : ℕ)
    (hk : 0 < k) (hd : 2 * (k : ℝ) < d) : Antitone (bankKappa d k) := by
  exact antitone_nat_of_succ_le (bankKappa_succ_le d k hk hd)

theorem bankKappa_le_one (d : ℝ) (k : ℕ)
    (hk : 0 < k) (hd : 2 * (k : ℝ) < d) (h : ℕ) : bankKappa d k h ≤ 1 := by
  exact (bankKappa_antitone d k hk hd (Nat.zero_le h)).trans_eq (bankKappa_zero d k)

theorem bankKappa_two (d : ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hd : 2 * (k : ℝ) < d) :
    bankKappa d k 2 = 1 - (d - 2 * k) / ((k : ℝ) * (d - 2)) := by
  have hkpos : 0 < k := by omega
  have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hden : (k : ℝ) * (d - 2) ≠ 0 := by
    apply ne_of_gt
    apply mul_pos (by exact_mod_cast hkpos)
    linarith
  rw [bankKappa, ite_eq_left (by omega), bankKappa_one d k hkpos hd, one_mul]
  simpa [bankFactor] using pair_defect_identity k d hden

theorem bankKappa_reserve (d : ℝ) (k h : ℕ)
    (hk : 2 ≤ k) (hd : 2 * (k : ℝ) < d) (hh : 2 ≤ h) :
    bankKappa d k h ≤ 1 - (d - 2 * k) / ((k : ℝ) * (d - 2)) := by
  exact (bankKappa_antitone d k (by omega) hd hh).trans_eq (bankKappa_two d k hk hd)

/-- A finite Bernoulli transform, with `r` the initial number of old positions. -/
def binomialTransform (c : ℕ → ℝ) (a : ℝ) : ℕ → ℕ → ℝ
  | 0, r => c r
  | n + 1, r => (1 - a) * binomialTransform c a n r +
      a * binomialTransform c a n (r + 1)

theorem binomialTransform_nonneg (c : ℕ → ℝ) (a : ℝ)
    (hc : ∀ r, 0 ≤ c r) (ha : 0 ≤ a) (ha1 : a ≤ 1) (n r : ℕ) :
    0 ≤ binomialTransform c a n r := by
  induction n generalizing r with
  | zero => exact hc r
  | succ n ih =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (ih r))
      (mul_nonneg ha (ih (r + 1)))

theorem binomialTransform_mono (c f : ℕ → ℝ) (a : ℝ)
    (hcf : ∀ r, c r ≤ f r) (ha : 0 ≤ a) (ha1 : a ≤ 1) (n r : ℕ) :
    binomialTransform c a n r ≤ binomialTransform f a n r := by
  induction n generalizing r with
  | zero => exact hcf r
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih r) (sub_nonneg.mpr ha1))
      (mul_le_mul_of_nonneg_left (ih (r + 1)) ha)

theorem binomialTransform_antitone_start (c : ℕ → ℝ) (a : ℝ)
    (hc : Antitone c) (ha : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    Antitone (binomialTransform c a n) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    intro r s hrs
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hrs) (sub_nonneg.mpr ha1))
      (mul_le_mul_of_nonneg_left (ih (Nat.add_le_add_right hrs 1)) ha)

theorem binomialTransform_antitone_degree (c : ℕ → ℝ) (a : ℝ)
    (hc : Antitone c) (ha : 0 ≤ a) (ha1 : a ≤ 1) (r : ℕ) :
    Antitone (fun n => binomialTransform c a n r) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := binomialTransform_antitone_start c a hc ha ha1 n (Nat.le_succ r)
  change (1 - a) * binomialTransform c a n r +
    a * binomialTransform c a n (r + 1) ≤ binomialTransform c a n r
  nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]

theorem binomialTransform_two (c : ℕ → ℝ) (a : ℝ)
    (hc0 : c 0 = 1) (hc1 : c 1 = 1) :
    binomialTransform c a 2 0 = 1 - (1 - c 2) * a ^ 2 := by
  simp only [binomialTransform, zero_add, hc0, hc1]
  ring

theorem bank_binomial_reserve (d a : ℝ) (k j : ℕ)
    (hk : 2 ≤ k) (hd : 2 * (k : ℝ) < d)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hj : 2 ≤ j) :
    binomialTransform (bankKappa d k) a j 0 ≤
      1 - ((d - 2 * k) / ((k : ℝ) * (d - 2))) * a ^ 2 := by
  calc
    _ ≤ binomialTransform (bankKappa d k) a 2 0 :=
      binomialTransform_antitone_degree _ a
        (bankKappa_antitone d k (by omega) hd) ha ha1 0 hj
    _ = _ := by
      rw [binomialTransform_two _ a (bankKappa_zero d k)
        (bankKappa_one d k (by omega) hd), bankKappa_two d k hk hd]
      ring

def binomialWeight (a : ℝ) (n h : ℕ) : ℝ :=
  a ^ h * (1 - a) ^ (n - h) * (n.choose h : ℝ)

theorem binomialWeight_zero (a : ℝ) (n : ℕ) :
    binomialWeight a n 0 = (1 - a) ^ n := by simp [binomialWeight]

theorem binomialWeight_above (a : ℝ) (n : ℕ) :
    binomialWeight a n (n + 1) = 0 := by simp [binomialWeight]

theorem binomialWeight_step (a : ℝ) (n h : ℕ) (hh : h ≤ n) :
    binomialWeight a (n + 1) (h + 1) =
      a * binomialWeight a n h + (1 - a) * binomialWeight a n (h + 1) := by
  unfold binomialWeight
  rw [Nat.choose_succ_succ, Nat.cast_add, mul_add]
  congr 1
  · rw [Nat.add_sub_add_right, pow_succ]
    ring
  · by_cases heq : h = n
    · subst h
      simp
    · have hlt : h < n := lt_of_le_of_ne hh heq
      rw [Nat.add_sub_add_right, show n - h = (n - (h + 1)) + 1 by omega, pow_succ]
      ring

theorem binomial_sum_step (c : ℕ → ℝ) (a : ℝ) (n r : ℕ) :
    (∑ h ∈ Finset.range (n + 2), binomialWeight a (n + 1) h * c (r + h)) =
      (1 - a) * (∑ h ∈ Finset.range (n + 1), binomialWeight a n h * c (r + h)) +
      a * (∑ h ∈ Finset.range (n + 1), binomialWeight a n h * c (r + 1 + h)) := by
  have hmiddle :
      (∑ h ∈ Finset.range (n + 1), binomialWeight a (n + 1) (h + 1) * c (r + (h + 1))) =
        a * (∑ h ∈ Finset.range (n + 1), binomialWeight a n h * c (r + 1 + h)) +
        (1 - a) * (∑ h ∈ Finset.range (n + 1),
          binomialWeight a n (h + 1) * c (r + (h + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    rw [binomialWeight_step a n h (by simpa using Finset.mem_range.mp hh)]
    have hr : r + (h + 1) = r + 1 + h := by omega
    rw [hr]
    ring
  have hshift :
      (∑ h ∈ Finset.range (n + 1), binomialWeight a n h * c (r + h)) =
        (∑ h ∈ Finset.range (n + 1), binomialWeight a n (h + 1) * c (r + (h + 1))) +
        (1 - a) ^ n * c r := by
    conv_lhs => rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ, binomialWeight_above, binomialWeight_zero]
    simp
  rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ', hmiddle,
    binomialWeight_zero, Nat.add_zero, hshift, pow_succ]
  ring

theorem binomialTransform_sum (c : ℕ → ℝ) (a : ℝ) (n r : ℕ) :
    binomialTransform c a n r =
      ∑ h ∈ Finset.range (n + 1), binomialWeight a n h * c (r + h) := by
  induction n generalizing r with
  | zero => simp [binomialTransform, binomialWeight]
  | succ n ih =>
    rw [binomialTransform, ih, ih]
    exact (binomial_sum_step c a n r).symm

theorem bank_binomial_sum_reserve (d a : ℝ) (k j : ℕ)
    (hk : 2 ≤ k) (hd : 2 * (k : ℝ) < d)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hj : 2 ≤ j) :
    (∑ h ∈ Finset.range (j + 1),
      a ^ h * (1 - a) ^ (j - h) * (j.choose h : ℝ) * bankKappa d k h) ≤
      1 - ((d - 2 * k) / ((k : ℝ) * (d - 2))) * a ^ 2 := by
  have := bank_binomial_reserve d a k j hk hd ha ha1 hj
  simpa [binomialTransform_sum, binomialWeight] using this

theorem bankFactor_mono_rank (d : ℝ) (k nu ell : ℕ)
    (hk : 0 < k) (hknu : k ≤ nu) (hell : ell ≤ k) (hd : 2 * (nu : ℝ) < d) :
    bankFactor d k ell ≤ bankFactor d nu ell := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hknu' : (k : ℝ) ≤ nu := by exact_mod_cast hknu
  have hnu : (0 : ℝ) < nu := lt_of_lt_of_le hkpos hknu'
  have hell' : (ell : ℝ) ≤ k := by exact_mod_cast hell
  have hdpos : 0 < d := by linarith
  have hlast : 0 < d - 2 * ell := by linarith
  unfold bankFactor
  apply (div_le_div_iff₀ (mul_pos hkpos hlast) (mul_pos hnu hlast)).2
  nlinarith [mul_nonneg (mul_nonneg hdpos.le hlast.le)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) ell) (sub_nonneg.mpr hknu'))]

theorem bankKappa_mono_rank (d : ℝ) (k nu : ℕ)
    (hk : 0 < k) (hknu : k ≤ nu) (hd : 2 * (nu : ℝ) < d) (h : ℕ) :
    bankKappa d k h ≤ bankKappa d nu h := by
  have hkreal : (k : ℝ) ≤ nu := by exact_mod_cast hknu
  have hdk : 2 * (k : ℝ) < d := by linarith
  have hnupos : 0 < nu := lt_of_lt_of_le hk hknu
  induction h with
  | zero => rfl
  | succ h ih =>
    by_cases hh : h < k
    · rw [bankKappa, bankKappa, ite_eq_left hh, ite_eq_left (lt_of_lt_of_le hh hknu)]
      exact mul_le_mul ih (bankFactor_mono_rank d k nu h hk hknu hh.le hd)
        (bankFactor_nonneg_le_one d k h hk hh.le hdk).1
        (bankKappa_nonneg d nu hnupos hd h)
    · rw [bankKappa, ite_eq_right hh]
      exact bankKappa_nonneg d nu hnupos hd (h + 1)

/-- The coefficient of the old bank majorant times the new exponential. -/
def bankMajorantCoeff (d : ℝ) (k : ℕ) (u v : ℝ) (j : ℕ) : ℝ :=
  (∑ h ∈ Finset.range (j + 1),
    (j.choose h : ℝ) * bankKappa d k h * u ^ h * v ^ (j - h)) / (j.factorial : ℝ)

theorem bankMajorantCoeff_nonneg (d : ℝ) (k j : ℕ) (u v : ℝ)
    (hk : 0 < k) (hd : 2 * (k : ℝ) < d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ bankMajorantCoeff d k u v j := by
  unfold bankMajorantCoeff
  apply div_nonneg
  · exact Finset.sum_nonneg fun h _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (bankKappa_nonneg d k hk hd h)) (pow_nonneg hu _)) (pow_nonneg hv _)
  · exact Nat.cast_nonneg _

theorem binomialWeight_scale (u v : ℝ) (j h : ℕ)
    (hsum : u + v ≠ 0) (hh : h ≤ j) :
    (u + v) ^ j * binomialWeight (u / (u + v)) j h =
      (j.choose h : ℝ) * u ^ h * v ^ (j - h) := by
  have hsub : 1 - u / (u + v) = v / (u + v) := by field_simp; ring
  have hpow : (u + v) ^ j = (u + v) ^ h * (u + v) ^ (j - h) := by
    rw [← pow_add, Nat.add_sub_of_le hh]
  unfold binomialWeight
  rw [hsub, div_pow, div_pow, hpow]
  field_simp

theorem bankMajorantCoeff_binomial (d : ℝ) (k j : ℕ) (u v : ℝ)
    (hsum : u + v ≠ 0) :
    bankMajorantCoeff d k u v j =
      ((u + v) ^ j / (j.factorial : ℝ)) *
        binomialTransform (bankKappa d k) (u / (u + v)) j 0 := by
  rw [binomialTransform_sum]
  simp only [Nat.zero_add]
  unfold bankMajorantCoeff
  rw [div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  have hs := binomialWeight_scale u v j h hsum (by simpa using Finset.mem_range.mp hh)
  calc
    (j.choose h : ℝ) * bankKappa d k h * u ^ h * v ^ (j - h) =
        ((j.choose h : ℝ) * u ^ h * v ^ (j - h)) * bankKappa d k h := by ring
    _ = _ := by rw [← hs]; ring

theorem bankMajorantCoeff_reserve (d : ℝ) (k j : ℕ) (u v : ℝ)
    (hk : 2 ≤ k) (hd : 2 * (k : ℝ) < d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : 0 < u + v) (hj : 2 ≤ j) :
    bankMajorantCoeff d k u v j ≤
      (1 - ((d - 2 * k) / ((k : ℝ) * (d - 2))) * (u / (u + v)) ^ 2) *
        (u + v) ^ j / (j.factorial : ℝ) := by
  have ha : 0 ≤ u / (u + v) := div_nonneg hu hsum.le
  have ha1 : u / (u + v) ≤ 1 := (div_le_one hsum).2 (by linarith)
  rw [bankMajorantCoeff_binomial d k j u v (ne_of_gt hsum)]
  have h := mul_le_mul_of_nonneg_left
    (bank_binomial_reserve d (u / (u + v)) k j hk hd ha ha1 hj)
    (div_nonneg (pow_nonneg hsum.le j) (Nat.cast_nonneg j.factorial))
  convert h using 1
  ring

theorem bankMajorantCoeff_zero (d : ℝ) (k : ℕ) (u v : ℝ) :
    bankMajorantCoeff d k u v 0 = 1 := by
  simp [bankMajorantCoeff, bankKappa]

theorem bankMajorantCoeff_one (d : ℝ) (k : ℕ) (u v : ℝ)
    (hk : 0 < k) (hd : 2 * (k : ℝ) < d) :
    bankMajorantCoeff d k u v 1 = u + v := by
  simp [bankMajorantCoeff, Finset.sum_range_succ, bankKappa_zero,
    bankKappa_one d k hk hd]
  ring

theorem bankMajorantCoeff_two (d : ℝ) (k : ℕ) (u v : ℝ)
    (hk : 0 < k) (hd : 2 * (k : ℝ) < d) :
    bankMajorantCoeff d k u v 2 = v ^ 2 / 2 + u * v + bankKappa d k 2 * u ^ 2 / 2 := by
  norm_num [bankMajorantCoeff, Finset.sum_range_succ, bankKappa_zero,
    bankKappa_one d k hk hd]
  ring

theorem bankMajorantCoeff_empty_intensity (d : ℝ) (k j : ℕ) (hj : 0 < j) :
    bankMajorantCoeff d k 0 0 j = 0 := by
  unfold bankMajorantCoeff
  have hzero : (∑ h ∈ Finset.range (j + 1),
      (j.choose h : ℝ) * bankKappa d k h * 0 ^ h * 0 ^ (j - h)) = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    by_cases hh : h = 0
    · simp [hh, Nat.ne_of_gt hj]
    · simp [hh]
  rw [hzero, zero_div]

theorem bankMajorantCoeff_poisson (d : ℝ) (k j : ℕ) (u v : ℝ)
    (hk : 2 ≤ k) (hd : 2 * (k : ℝ) < d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    bankMajorantCoeff d k u v j ≤ (u + v) ^ j / (j.factorial : ℝ) := by
  by_cases hj0 : j = 0
  · subst j
    simp [bankMajorantCoeff_zero]
  by_cases hj1 : j = 1
  · subst j
    simp [bankMajorantCoeff_one d k u v (by omega) hd]
  have hj : 2 ≤ j := by omega
  by_cases hsum : 0 < u + v
  · have hreserve := bankMajorantCoeff_reserve d k j u v hk hd hu hv hsum hj
    have heps := (physical_reserve_pos_le_one k d (by exact_mod_cast (show 1 ≤ k by omega)) hd).1
    have hsub : 1 - ((d - 2 * k) / ((k : ℝ) * (d - 2))) * (u / (u + v)) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg heps.le (sq_nonneg (u / (u + v)))]
    exact hreserve.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg (add_nonneg hu hv) j) hsub) (Nat.cast_nonneg _))
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst u
    subst v
    rw [bankMajorantCoeff_empty_intensity d k j (by omega)]
    simp [hj0]

def bankDenominator (d : ℝ) (h : ℕ) : ℝ :=
  ∏ ell ∈ Finset.range h, (d - 2 * (ell : ℝ))

theorem bankDenominator_pos (d : ℝ) (k h : ℕ)
    (hh : h ≤ k) (hd : 2 * (k : ℝ) < d) : 0 < bankDenominator d h := by
  apply Finset.prod_pos
  intro ell hell
  have hell' : (ell : ℝ) ≤ k := by
    exact_mod_cast (le_trans (Nat.le_of_lt (Finset.mem_range.mp hell)) hh)
  linarith

theorem bankKappa_falling_quotient (d : ℝ) (k h : ℕ) (hh : h ≤ k) :
    bankKappa d k h =
      d ^ h * (∏ ell ∈ Finset.range h, ((k : ℝ) - ell)) /
        ((k : ℝ) ^ h * bankDenominator d h) := by
  rw [bankKappa_product d k h hh]
  simp only [bankFactor, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, bankDenominator]

theorem bankMajorantCoeff_convolution (d : ℝ) (k j : ℕ) (u v : ℝ) :
    bankMajorantCoeff d k u v j =
      ∑ h ∈ Finset.range (j + 1),
        (bankKappa d k h * u ^ h / (h.factorial : ℝ)) *
          (v ^ (j - h) / ((j - h).factorial : ℝ)) := by
  unfold bankMajorantCoeff
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  have hle : h ≤ j := by simpa using Finset.mem_range.mp hh
  have hfact : (j.choose h : ℝ) * (h.factorial : ℝ) * ((j - h).factorial : ℝ) =
      (j.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hj0 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hh0 : (h.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero h
  have hrest0 : ((j - h).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j - h)
  field_simp
  nlinarith [congrArg (fun z : ℝ => bankKappa d k h * u ^ h * v ^ (j - h) * z) hfact]

end PoissonReserve
