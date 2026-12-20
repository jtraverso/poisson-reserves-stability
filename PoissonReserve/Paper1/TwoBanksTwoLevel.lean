module

public import PoissonReserve.Paper1.TwoBanksAdaptive

/-!
# P9, two banks: the two-level bound and the adaptive common reserve

* `twoBank_two_level`: for `2 ≤ j ≤ s ≤ d`,
  `j! J_j ≤ C_j(1/s) [R_d(j-1) Λ^j + (R_d(j) - R_d(j-1)) (L_0^j + L_1^j)]`, i.e.
  `j! J_j/Λ^j ≤ C_j(1/s) R_d(j) [1 - (j-1)/d (1 - α_1^j - α_2^j)]`.
* `twoBank_adaptive_reserve`: if `h ≥ 0` satisfies
  `h ∑_{a<j} a/(1 - aγ₀) ≤ (j-1)(1 - α_1^j - α_2^j)/d` for every `2 ≤ j ≤ s`, then every activity
  with bank shares `α_1 Λ, α_2 Λ` has the profile `C_j(γ₀ + h)` through rank `s`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1.TwoBanks

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

theorem elementaryCoefficient_zero' (x : R → ℝ) : elementaryCoefficient univ x 0 = 1 := by
  simp [elementaryCoefficient, monomial]

/-- The two-level bound. -/
theorem twoBank_two_level {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hsd : Fintype.card R ≤ Fintype.card C) (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (j : ℕ) (hj2 : 2 ≤ j) (hjs : j ≤ Fintype.card R) :
    (generatingPolynomial (weight p) output a).coeff j ≤
      degreeProfile (1 / Fintype.card R) j / (j.factorial : ℝ) *
        (bankRatio (Fintype.card C) (j - 1) * lawIntensity (weight p) output a ^ j +
          (bankRatio (Fintype.card C) j - bankRatio (Fintype.card C) (j - 1)) *
            (typeShare p a (some 0) ^ j + typeShare p a (some 1) ^ j)) := by
  have hs : 1 ≤ Fintype.card R := by omega
  set d := Fintype.card C
  set ζ := bankRatio d (j - 1)
  have hjd : j ≤ d := hjs.trans hsd
  have hmono : ζ ≤ bankRatio d j := bankRatio_mono (by omega) hjd
  have hW : elementaryCoefficient univ (rowIntensity p a) j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        degreeProfile (1 / Fintype.card R) j := by
    have hmac := maclaurin_finset (univ : Finset R) (rowIntensity p a) j
      (fun i _ => rowIntensity_nonneg hp ha i)
    rwa [card_univ, ← lawIntensity_eq hp hsd, choose_mul_pow_eq _ _ hjs hs] at hmac
  set E : Option (Fin 2) → ℝ := fun t => elementaryCoefficient univ (fun i => typeWeight p a i t) j
  have hE : ∀ t, 0 ≤ E t := fun t => elementaryCoefficient_nonneg _ _ _
    (fun i _ => mul_nonneg (hp.1 i t) (rowMass_nonneg ha i t))
  have hterm : ∀ u ∈ range (j + 1), ∀ v ∈ range (j + 1 - u),
      max (bankRatio d u * bankRatio d v - ζ) 0 *
        ∏ t, elementaryCoefficient univ (fun i => typeWeight p a i t) (kvec (j - u - v) u v t) ≤
      (if j = u ∧ 0 = v then (bankRatio d j - ζ) * E (some 0) else 0) +
      (if 0 = u ∧ j = v then (bankRatio d j - ζ) * E (some 1) else 0) := by
    intro u hu v hv
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    by_cases h1 : j = u ∧ 0 = v
    · obtain ⟨rfl, rfl⟩ := h1
      rw [if_pos ⟨rfl, rfl⟩, if_neg (by omega), add_zero, bankRatio_zero, mul_one,
        max_eq_left (by linarith)]
      rw [Fintype.prod_option, Fin.prod_univ_two]
      simp [kvec, elementaryCoefficient_zero', E]
    by_cases h2 : 0 = u ∧ j = v
    · obtain ⟨rfl, rfl⟩ := h2
      rw [if_neg h1, if_pos ⟨rfl, rfl⟩, zero_add, bankRatio_zero, one_mul,
        max_eq_left (by linarith)]
      rw [Fintype.prod_option, Fin.prod_univ_two]
      simp [kvec, elementaryCoefficient_zero', E]
    rw [if_neg h1, if_neg h2, add_zero]
    have hle : bankRatio d u * bankRatio d v ≤ ζ := by
      rcases Nat.eq_zero_or_pos u with hu0 | hu0
      · subst hu0
        rw [bankRatio_zero, one_mul]
        exact bankRatio_mono (by omega) (by omega)
      rcases Nat.eq_zero_or_pos v with hv0 | hv0
      · subst hv0
        rw [bankRatio_zero, mul_one]
        exact bankRatio_mono (by omega) (by omega)
      exact (bankRatio_mul_le_pred hu0 hv0 (by omega)).trans (bankRatio_mono (by omega) (by omega))
    rw [max_eq_right (by linarith), zero_mul]
  refine (twoBank_dual_bound hp ha hsd j ζ (bankRatio_nonneg _ _)).trans ?_
  have hsum := sum_le_sum fun u hu => sum_le_sum fun v hv => hterm u hu v hv
  simp only [sum_add_distrib] at hsum
  rw [sum_pair_indicator j j 0 (by omega), sum_pair_indicator j 0 j (by omega)] at hsum
  have h0 := elementary_type_le hp ha (some 0) j hjs hs
  have h1 := elementary_type_le hp ha (some 1) j hjs hs
  have hζ0 : 0 ≤ ζ := bankRatio_nonneg _ _
  have hdiff : 0 ≤ bankRatio d j - ζ := by linarith
  calc ζ * elementaryCoefficient univ (rowIntensity p a) j + _ ≤
      ζ * (lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        degreeProfile (1 / Fintype.card R) j) +
      ((bankRatio d j - ζ) * (typeShare p a (some 0) ^ j / (j.factorial : ℝ) *
        degreeProfile (1 / Fintype.card R) j) +
       (bankRatio d j - ζ) * (typeShare p a (some 1) ^ j / (j.factorial : ℝ) *
        degreeProfile (1 / Fintype.card R) j)) := by
        gcongr
        · exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_left h0 hdiff)
            (mul_le_mul_of_nonneg_left h1 hdiff))
    _ = _ := by ring

/-- `∏ (1 - v_a) ≥ 1 - ∑ v_a` for `0 ≤ v_a ≤ 1`. -/
theorem one_sub_sum_le_prod (n : ℕ) (v : ℕ → ℝ) (h0 : ∀ a, 0 ≤ v a) (h1 : ∀ a, v a ≤ 1) :
    1 - ∑ a ∈ range n, v a ≤ ∏ a ∈ range n, (1 - v a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    have hS : 0 ≤ ∑ a ∈ range n, v a := sum_nonneg fun a _ => h0 a
    have hv := h1 n
    calc 1 - (∑ a ∈ range n, v a + v n) ≤ (1 - ∑ a ∈ range n, v a) * (1 - v n) := by
          nlinarith [h0 n]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)

theorem uniformReserve_factor_pos {s d a : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) (ha : a < s) :
    0 < 1 - (a : ℝ) * uniformReserve s d := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0; simp
  have hsR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    linarith
  unfold uniformReserve
  rw [sub_pos, mul_div_assoc', div_lt_one (by positivity)]
  have has : (a : ℝ) ≤ s - 1 := by
    have : a + 1 ≤ s := ha
    have : ((a + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast this
    push_cast at this
    linarith
  have hds : (0 : ℝ) ≤ (d : ℝ) - s := by
    have : (s : ℝ) ≤ d := by exact_mod_cast hsd
    linarith
  nlinarith

/-- Raising `γ₀` by `h` costs at most `h ∑ a/(1 - aγ₀)` relatively. -/
theorem profile_shift_ge {s d j : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) (hjs : j ≤ s) (h x : ℝ)
    (hh : 0 ≤ h) (hx : x ≤ 1)
    (hsum : h * ∑ a ∈ range j, (a : ℝ) / (1 - a * uniformReserve s d) ≤ x) :
    degreeProfile (uniformReserve s d) j * (1 - x) ≤ degreeProfile (uniformReserve s d + h) j := by
  set γ := uniformReserve s d
  have hpos : ∀ a ∈ range j, 0 < 1 - (a : ℝ) * γ := fun a ha =>
    uniformReserve_factor_pos hs hsd (by have := mem_range.mp ha; omega)
  set v : ℕ → ℝ := fun a => if a < j then (a : ℝ) * h / (1 - a * γ) else 0
  have hv0 : ∀ a, 0 ≤ v a := by
    intro a
    simp only [v]
    split_ifs with ha
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hh) (hpos a (mem_range.mpr ha)).le
    · exact le_rfl
  have hvsum : ∑ a ∈ range j, v a ≤ x := by
    refine le_trans (le_of_eq ?_) hsum
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    simp only [v, if_pos (mem_range.mp ha)]
    ring
  have hv1 : ∀ a, v a ≤ 1 := by
    intro a
    by_cases ha : a < j
    · have := single_le_sum (fun b _ => hv0 b) (mem_range.mpr ha) |>.trans hvsum
      linarith
    · simp only [v, if_neg ha]; norm_num
  have hprod := one_sub_sum_le_prod j v hv0 hv1
  have hfac : degreeProfile (γ + h) j = degreeProfile γ j * ∏ a ∈ range j, (1 - v a) := by
    rw [degreeProfile, degreeProfile, ← prod_mul_distrib]
    refine prod_congr rfl fun a ha => ?_
    have hp := (hpos a ha).ne'
    simp only [v, if_pos (mem_range.mp ha)]
    field_simp
    ring
  rw [hfac]
  have hD : 0 ≤ degreeProfile γ j := prod_nonneg fun a ha => (hpos a ha).le
  exact mul_le_mul_of_nonneg_left (by linarith) hD

/-- **Adaptive common reserve for a declared activity mix.** -/
theorem twoBank_adaptive_reserve {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : 1 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C)
    (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα : α₁ + α₂ ≤ 1)
    (h : ℝ) (hh : 0 ≤ h)
    (hmin : ∀ j, 2 ≤ j → j ≤ Fintype.card R →
      h * ∑ a ∈ range j, (a : ℝ) / (1 - a * uniformReserve (Fintype.card R) (Fintype.card C)) ≤
        ((j : ℝ) - 1) * (1 - α₁ ^ j - α₂ ^ j) / Fintype.card C)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (h₁ : typeShare p a (some 0) = α₁ * lawIntensity (weight p) output a)
    (h₂ : typeShare p a (some 1) = α₂ * lawIntensity (weight p) output a) :
    ∀ j ≤ Fintype.card R, (generatingPolynomial (weight p) output a).coeff j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        degreeProfile (uniformReserve (Fintype.card R) (Fintype.card C) + h) j := by
  intro j hjs
  set Λ := lawIntensity (weight p) output a
  set d := Fintype.card C
  set s := Fintype.card R
  have hΛ : 0 ≤ Λ := lawIntensity_nonneg _ _ (weight_probability hp hsd).1 a ha
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [generatingPolynomial_coeff_zero _ _ (weight_probability hp hsd)]
      simp [degreeProfile_zero]
    · rw [generatingPolynomial_coeff_one]
      simp [degreeProfile_one, lawIntensity, Λ]
  have hjd : j ≤ d := hjs.trans hsd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set q := α₁ ^ j + α₂ ^ j
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    have e1 := pow_le_of_le_one hα₁ (by linarith) (by omega : j ≠ 0)
    have e2 := pow_le_of_le_one hα₂ (by linarith) (by omega : j ≠ 0)
    simp only [q]
    linarith
  set x := ((j : ℝ) - 1) * (1 - q) / d
  have hx0 : 0 ≤ x := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hdpos.le
  have hx1 : x ≤ 1 := by
    rw [div_le_one hdpos]
    have : (j : ℝ) ≤ d := by exact_mod_cast hjd
    nlinarith
  have hstep : bankRatio d j = bankRatio d (j - 1) * ((d : ℝ) / ((d : ℝ) - ((j - 1 : ℕ) : ℝ))) := by
    rw [← bankRatio_succ (by omega), show j - 1 + 1 = j by omega]
  have hden : (0 : ℝ) < (d : ℝ) - ((j - 1 : ℕ) : ℝ) := by
    have : ((j - 1 : ℕ) : ℝ) < d := by exact_mod_cast (by omega : j - 1 < d)
    linarith
  have hprev : bankRatio d (j - 1) = bankRatio d j * (1 - ((j : ℝ) - 1) / d) := by
    rw [hstep]
    have hc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
    rw [hc] at hden ⊢
    field_simp
  have htwo := twoBank_two_level hp hsd a ha j hj2 hjs
  rw [h₁, h₂, mul_pow, mul_pow] at htwo
  have hrw : degreeProfile (1 / s) j / (j.factorial : ℝ) *
      (bankRatio d (j - 1) * Λ ^ j + (bankRatio d j - bankRatio d (j - 1)) *
        (α₁ ^ j * Λ ^ j + α₂ ^ j * Λ ^ j)) =
      Λ ^ j / (j.factorial : ℝ) * (degreeProfile (1 / s) j * bankRatio d j * (1 - x)) := by
    rw [hprev]
    simp only [x, q]
    field_simp
    ring
  rw [hrw] at htwo
  refine htwo.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg hΛ j)
    (Nat.cast_nonneg _)))
  calc degreeProfile (1 / s) j * bankRatio d j * (1 - x)
      ≤ degreeProfile (uniformReserve s d) j * (1 - x) :=
        mul_le_mul_of_nonneg_right (uniform_profile_le hs hsd hjs) (by linarith)
    _ ≤ _ := profile_shift_ge hs hsd hjs h x hh hx1
        ((hmin j hj2 hjs).trans (le_of_eq (by simp only [x, q]; ring)))

end PoissonReserve.Paper1.TwoBanks
