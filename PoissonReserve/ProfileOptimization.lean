module

public import PoissonReserve.ReserveSpending

/-!
# Algebraic interfaces for the R014 profile optimization

This isolated module proves quadratic averaging inequalities, the ratio
calculation, the all-degree profile implication of a recurrence, exact
all-degree scalar repair spending and its degree-two maximality, and the
endpoint size certificate. The physical matching construction and the
combinatorial derivation of the recurrence remain written proofs.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve.Optimization

theorem pair_degree_two_gap (c x y : ℝ) :
    (2 * c + 1) * ((x + y) / 2) ^ 2 -
      (c * x ^ 2 + x * y + c * y ^ 2) =
      (1 - 2 * c) * (x - y) ^ 2 / 4 := by ring

theorem pair_degree_two_average (c x y : ℝ) (hc : c ≤ 1 / 2) :
    c * x ^ 2 + x * y + c * y ^ 2 ≤ (2 * c + 1) * ((x + y) / 2) ^ 2 := by
  have h := mul_nonneg (by linarith : 0 ≤ 1 - 2 * c) (sq_nonneg (x - y))
  linarith [pair_degree_two_gap c x y]

theorem pair_degree_three_gap (c x y : ℝ) :
    2 * c * ((x + y) / 2) ^ 3 - c * x * y * (x + y) =
      c * (x + y) * (x - y) ^ 2 / 4 := by ring

theorem pair_degree_three_average (c x y : ℝ)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c * x * y * (x + y) ≤ 2 * c * ((x + y) / 2) ^ 3 := by
  have h := mul_nonneg (mul_nonneg hc (add_nonneg hx hy)) (sq_nonneg (x - y))
  linarith [pair_degree_three_gap c x y]

theorem pair_degree_four_gap (c x y : ℝ) :
    c ^ 2 * ((x + y) / 2) ^ 4 - c ^ 2 * x ^ 2 * y ^ 2 =
      c ^ 2 * (x - y) ^ 2 * (x ^ 2 + 6 * x * y + y ^ 2) / 16 := by ring

theorem pair_degree_four_average (c x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c ^ 2 * x ^ 2 * y ^ 2 ≤ c ^ 2 * ((x + y) / 2) ^ 4 := by
  have hxy : 0 ≤ x ^ 2 + 6 * x * y + y ^ 2 := by positivity
  have h := mul_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg (x - y))) hxy
  linarith [pair_degree_four_gap c x y]

theorem quadratic_recurrence_step (s j c aprev a anext : ℝ)
    (hc : 0 ≤ c)
    (hrec : (j + 1) * anext = (s - j) * a + c * (2 * s - j + 1) * aprev)
    (hslot : (2 * s - j + 1) * aprev ≤ 2 * j * a) :
    (j + 1) * anext ≤ (s - j * (1 - 2 * c)) * a := by
  have h := mul_le_mul_of_nonneg_left hslot hc
  nlinarith

theorem factorial_profile_from_recurrence
    (a : ℕ → ℝ) (s r : ℝ) (nu : ℕ)
    (hs : 0 < s) (hr : 0 ≤ r) (hnu : (nu : ℝ) * r ≤ s)
    (ha0 : a 0 = 1)
    (hstep : ∀ j < nu, ((j : ℝ) + 1) * a (j + 1) ≤ (s - (j : ℝ) * r) * a j) :
    ∀ j ≤ nu, (Nat.factorial j : ℝ) * a j ≤ s ^ j * degreeProfile (r / s) j := by
  intro j
  induction j with
  | zero =>
      intro _
      simp [ha0, degreeProfile_zero]
  | succ j ih =>
      intro hj
      have hjnu : j < nu := by omega
      have hih := ih (by omega : j ≤ nu)
      have hjcast : (j : ℝ) ≤ nu := by exact_mod_cast Nat.le_of_lt hjnu
      have hfac : 0 ≤ s - (j : ℝ) * r := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hjcast) hr]
      have hfact : 0 ≤ (Nat.factorial j : ℝ) := Nat.cast_nonneg _
      calc
        (Nat.factorial (j + 1) : ℝ) * a (j + 1) =
            (Nat.factorial j : ℝ) * (((j : ℝ) + 1) * a (j + 1)) := by
              rw [Nat.factorial_succ]
              push_cast
              ring
        _ ≤ (Nat.factorial j : ℝ) * ((s - (j : ℝ) * r) * a j) :=
          mul_le_mul_of_nonneg_left (hstep j hjnu) hfact
        _ = (s - (j : ℝ) * r) * ((Nat.factorial j : ℝ) * a j) := by ring
        _ ≤ (s - (j : ℝ) * r) * (s ^ j * degreeProfile (r / s) j) :=
          mul_le_mul_of_nonneg_left hih hfac
        _ = s ^ (j + 1) * degreeProfile (r / s) (j + 1) := by
          rw [degreeProfile_succ, pow_succ]
          field_simp

def repairProfile (gamma alpha : ℝ) : ℝ := 1 - (1 - gamma) / alpha ^ 2

theorem repairProfile_equation (gamma alpha : ℝ) (ha : alpha ≠ 0) :
    alpha ^ 2 * (1 - repairProfile gamma alpha) = 1 - gamma := by
  unfold repairProfile
  field_simp
  ring

theorem repairProfile_degree_two_maximal (gamma alpha eta : ℝ)
    (ha : 0 < alpha) (h : 1 - gamma ≤ alpha ^ 2 * (1 - eta)) :
    eta ≤ repairProfile gamma alpha := by
  have h' : (1 - gamma) / alpha ^ 2 ≤ 1 - eta :=
    (div_le_iff₀ (sq_pos_of_pos ha)).mpr (by simpa [mul_comm] using h)
  unfold repairProfile
  linarith

theorem repairProfile_factor_identity (gamma alpha ell : ℝ) (ha : alpha ≠ 0) :
    alpha ^ 2 * (1 - ell * repairProfile gamma alpha) - (1 - ell * gamma) =
      (ell - 1) * (1 - alpha ^ 2) := by
  unfold repairProfile
  field_simp
  ring

theorem repairProfile_factor_bound (gamma alpha ell : ℝ)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hell : 1 ≤ ell) :
    1 - ell * gamma ≤ alpha ^ 2 * (1 - ell * repairProfile gamma alpha) := by
  have hasq : alpha ^ 2 ≤ 1 := by nlinarith
  have h := mul_nonneg (sub_nonneg.mpr hell) (sub_nonneg.mpr hasq)
  linarith [repairProfile_factor_identity gamma alpha ell (ne_of_gt ha)]

theorem repairProfile_le_original (gamma alpha : ℝ)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hg1 : gamma ≤ 1) :
    repairProfile gamma alpha ≤ gamma := by
  have hasq : alpha ^ 2 ≤ 1 := by nlinarith
  have h : 1 - gamma ≤ (1 - gamma) / alpha ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hg1) (sub_nonneg.mpr hasq)]
  unfold repairProfile
  linarith

theorem repairProfile_nonneg_iff (gamma alpha : ℝ) (ha : 0 < alpha) :
    0 ≤ repairProfile gamma alpha ↔ 1 - alpha ^ 2 ≤ gamma := by
  unfold repairProfile
  have hasq := sq_pos_of_pos ha
  constructor
  · intro h
    have hdiv : (1 - gamma) / alpha ^ 2 ≤ 1 := by linarith
    have hnum := (div_le_iff₀ hasq).mp hdiv
    linarith
  · intro h
    have hnum : 1 - gamma ≤ 1 * alpha ^ 2 := by linarith
    have hdiv := (div_le_iff₀ hasq).mpr hnum
    linarith

theorem repairProfile_product_spending (gamma alpha : ℝ)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hg : 0 ≤ gamma)
    (hgp : 0 ≤ repairProfile gamma alpha) :
    ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) * gamma ≤ 1) →
      degreeProfile gamma (n + 1) ≤
        alpha ^ (2 * n) * degreeProfile (repairProfile gamma alpha) (n + 1) := by
  intro n
  induction n with
  | zero =>
      intro _
      simp [degreeProfile_one]
  | succ n ih =>
      intro hbound
      have hbound0 : (((n + 1 : ℕ) : ℝ) * gamma ≤ 1) := by
        push_cast at hbound ⊢
        nlinarith
      have hg1 : gamma ≤ 1 := by
        have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) hg]
      have horder := repairProfile_le_original gamma alpha ha ha1 hg1
      have hnewbound : (((n + 1 : ℕ) : ℝ) * repairProfile gamma alpha ≤ 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))
          (sub_nonneg.mpr horder)]
      have hpnew := degreeProfile_nonneg (repairProfile gamma alpha) (n + 1) hgp hnewbound
      have hf0 : 0 ≤ 1 - ((n + 1 : ℕ) : ℝ) * gamma := by linarith
      have hfactor := repairProfile_factor_bound gamma alpha ((n + 1 : ℕ) : ℝ) ha ha1
        (by exact_mod_cast Nat.succ_pos n)
      have hprod := mul_le_mul (ih hbound0) hfactor hf0
        (mul_nonneg (pow_nonneg (le_of_lt ha) _) hpnew)
      rw [degreeProfile_succ gamma (n + 1),
        degreeProfile_succ (repairProfile gamma alpha) (n + 1)]
      calc
        _ ≤ (alpha ^ (2 * n) * degreeProfile (repairProfile gamma alpha) (n + 1)) *
            (alpha ^ 2 * (1 - ((n + 1 : ℕ) : ℝ) * repairProfile gamma alpha)) := hprod
        _ = alpha ^ (2 * (n + 1)) *
            (degreeProfile (repairProfile gamma alpha) (n + 1) *
              (1 - ((n + 1 : ℕ) : ℝ) * repairProfile gamma alpha)) := by
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
          ring

theorem repairProfile_all_degree_spending (gamma alpha : ℝ) (j : ℕ)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hg : 0 ≤ gamma)
    (hgp : 0 ≤ repairProfile gamma alpha)
    (hj : 2 ≤ j) (hbound : (j : ℝ) * gamma ≤ 1) :
    degreeProfile gamma j ≤ alpha ^ j * degreeProfile (repairProfile gamma alpha) j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hmain := repairProfile_product_spending gamma alpha ha ha1 hg hgp n hbound
  have hg1 : gamma ≤ 1 := by
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hg]
  have horder := repairProfile_le_original gamma alpha ha ha1 hg1
  have hnewbound : (((n + 1 : ℕ) : ℝ) * repairProfile gamma alpha ≤ 1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))
      (sub_nonneg.mpr horder)]
  have hprof := degreeProfile_nonneg (repairProfile gamma alpha) (n + 1) hgp hnewbound
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (le_of_lt ha) ha1 (by omega : n + 1 ≤ 2 * n)) hprof)

def liftReserve (s t : ℝ) : ℝ := t / (s * (3 + t))
def repairAlpha (d t : ℝ) : ℝ := 1 - t / (d * (3 + t))
def repairedReserve (s d t : ℝ) : ℝ := repairProfile (liftReserve s t) (repairAlpha d t)
def normalizedReserve (s d t : ℝ) : ℝ :=
  (d * (d - 2 * s) * (3 + t) + s * t) / (3 * d + (d - 1) * t) ^ 2

theorem endpoint_size_identity (s : ℝ) :
    867 * (3 * s - 1) * (7 * s - 4) - 88 * (14 * s - 5) ^ 2 =
      (s - 4) * (959 * s - 317) := by ring

theorem endpoint_size_polynomial_bound (s : ℝ) (hs : 4 ≤ s) :
    88 * (14 * s - 5) ^ 2 ≤ 867 * (3 * s - 1) * (7 * s - 4) := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ 959 * s - 317)
  linarith [endpoint_size_identity s]

theorem endpoint_size_bound (s : ℝ) (hs : 4 ≤ s) :
    88 / 867 ≤ (3 * s - 1) * (7 * s - 4) / (14 * s - 5) ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 14 * s - 5))).mpr
  have h := endpoint_size_polynomial_bound s hs
  linarith

theorem repairedReserve_sharp_four :
    repairedReserve 4 13 1 = 22 / 867 := by
  norm_num [repairedReserve, repairProfile, liftReserve, repairAlpha]

theorem normalizedReserve_small_cases :
    (88 / 867 : ℝ) ≤ normalizedReserve 1 5 1 ∧
    (88 / 867 : ℝ) ≤ normalizedReserve 2 7 1 ∧
    (88 / 867 : ℝ) ≤ normalizedReserve 3 11 1 := by
  norm_num [normalizedReserve]

theorem affine_square_endpoint_identity (A B V W t : ℝ) :
    (A + B * t) * (V + W) ^ 2 - (A + B) * (V + W * t) ^ 2 =
      (1 - t) * (A * W * (2 * V + W) - B * V ^ 2 + t * W ^ 2 * (A + B)) := by ring

theorem affine_square_endpoint_bound (A B V W t : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : 0 < V) (hW : 0 ≤ W)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hbudget : B * V ≤ 2 * A * W) :
    (A + B) / (V + W) ^ 2 ≤ (A + B * t) / (V + W * t) ^ 2 := by
  have hconstant : 0 ≤ A * W * (2 * V + W) - B * V ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hbudget (le_of_lt hV)
    nlinarith [mul_nonneg hA (sq_nonneg W)]
  have hlast : 0 ≤ t * W ^ 2 * (A + B) := by positivity
  have hprod := mul_nonneg (sub_nonneg.mpr ht1) (add_nonneg hconstant hlast)
  apply (div_le_div_iff₀
    (sq_pos_of_pos (by linarith : 0 < V + W))
    (sq_pos_of_pos (by positivity : 0 < V + W * t))).mpr
  linarith [affine_square_endpoint_identity A B V W t]

theorem normalizedReserve_time_bound (s d t : ℝ)
    (hs : 1 ≤ s) (hd : 3 * s ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    normalizedReserve s d 1 ≤ normalizedReserve s d t := by
  let A := d * (d - 2 * s)
  have hd3 : 3 ≤ d := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hA : 0 ≤ A := mul_nonneg hd0 (by linarith)
  have hAds : d * s ≤ A := by
    have h := mul_nonneg hd0 (sub_nonneg.mpr hd)
    dsimp [A]
    nlinarith
  have hgap := mul_nonneg hA (by linarith : 0 ≤ d - 3)
  have hbudget : (A + s) * (3 * d) ≤ 2 * (3 * A) * (d - 1) := by nlinarith
  have hmain := affine_square_endpoint_bound (3 * A) (A + s) (3 * d) (d - 1) t
    (by positivity) (by positivity) (by positivity) (by linarith) ht ht1 hbudget
  have hleft : normalizedReserve s d 1 = (3 * A + (A + s)) / (3 * d + (d - 1)) ^ 2 := by
    unfold normalizedReserve
    dsimp [A]
    congr 1 <;> ring
  have hright : normalizedReserve s d t =
      (3 * A + (A + s) * t) / (3 * d + (d - 1) * t) ^ 2 := by
    unfold normalizedReserve
    dsimp [A]
    congr 1
    ring
  rw [hleft, hright]
  exact hmain

theorem endpoint_bank_difference_identity (s d u : ℝ) :
    (4 * d * (d - 2 * s) + s) * (4 * u - 1) ^ 2 -
      (4 * u * (u - 2 * s) + s) * (4 * d - 1) ^ 2 =
      4 * (d - u) * (4 * s - 1) * (8 * d * u - d - u) := by ring

theorem normalizedReserve_at_one (s d : ℝ) :
    normalizedReserve s d 1 = (4 * d * (d - 2 * s) + s) / (4 * d - 1) ^ 2 := by
  unfold normalizedReserve
  congr 1 <;> ring

theorem normalizedReserve_bank_bound (s u d : ℝ)
    (hs : 1 / 4 ≤ s) (hu : 1 ≤ u) (hd : u ≤ d) :
    normalizedReserve s u 1 ≤ normalizedReserve s d 1 := by
  have hd1 : 1 ≤ d := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hterm : 0 ≤ 8 * d * u - d - u := by
    have h1 := mul_nonneg hd0 (sub_nonneg.mpr hu)
    have h2 := mul_nonneg hu0 (sub_nonneg.mpr hd1)
    nlinarith [mul_nonneg hd0 hu0]
  have hprod : 0 ≤ 4 * (d - u) * (4 * s - 1) * (8 * d * u - d - u) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hd))
      (by linarith)) hterm
  rw [normalizedReserve_at_one, normalizedReserve_at_one]
  apply (div_le_div_iff₀
    (sq_pos_of_pos (by linarith : 0 < 4 * u - 1))
    (sq_pos_of_pos (by linarith : 0 < 4 * d - 1))).mpr
  linarith [endpoint_bank_difference_identity s d u]

theorem normalizedReserve_half_size (s : ℝ) :
    normalizedReserve s ((7 * s - 2) / 2) 1 =
      (3 * s - 1) * (7 * s - 4) / (14 * s - 5) ^ 2 := by
  rw [normalizedReserve_at_one]
  congr 1 <;> ring

theorem normalizedReserve_large_size_bound (s d t : ℝ)
    (hs : 4 ≤ s) (hd : (7 * s - 2) / 2 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    88 / 867 ≤ normalizedReserve s d t := by
  have hsize : 88 / 867 ≤ normalizedReserve s ((7 * s - 2) / 2) 1 := by
    rw [normalizedReserve_half_size]
    exact endpoint_size_bound s hs
  have hbank := normalizedReserve_bank_bound s ((7 * s - 2) / 2) d
    (by linarith) (by linarith) hd
  have htime := normalizedReserve_time_bound s d t
    (by linarith) (by linarith) ht ht1
  exact hsize.trans (hbank.trans htime)

theorem normalizedReserve_physical_size_bound (s d t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsize : (4 ≤ s ∧ (7 * s - 2) / 2 ≤ d) ∨
      (s = 1 ∧ 5 ≤ d) ∨ (s = 2 ∧ 7 ≤ d) ∨ (s = 3 ∧ 11 ≤ d)) :
    88 / 867 ≤ normalizedReserve s d t := by
  rcases hsize with ⟨hs, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · exact normalizedReserve_large_size_bound s d t hs hd ht ht1
  · exact normalizedReserve_small_cases.1.trans
      ((normalizedReserve_bank_bound 1 5 d (by norm_num) (by norm_num) hd).trans
        (normalizedReserve_time_bound 1 d t (by norm_num) (by linarith) ht ht1))
  · exact normalizedReserve_small_cases.2.1.trans
      ((normalizedReserve_bank_bound 2 7 d (by norm_num) (by norm_num) hd).trans
        (normalizedReserve_time_bound 2 d t (by norm_num) (by linarith) ht ht1))
  · exact normalizedReserve_small_cases.2.2.trans
      ((normalizedReserve_bank_bound 3 11 d (by norm_num) (by norm_num) hd).trans
        (normalizedReserve_time_bound 3 d t (by norm_num) (by linarith) ht ht1))

theorem repairAlpha_ratio (d t : ℝ) (hd : d ≠ 0) (ht : 3 + t ≠ 0) :
    repairAlpha d t = (3 * d + (d - 1) * t) / (d * (3 + t)) := by
  unfold repairAlpha
  field_simp
  ring

theorem repairedReserve_normalization (s d t : ℝ)
    (hs : s ≠ 0) (hd : d ≠ 0) (ht : 3 + t ≠ 0)
    (hden : 3 * d + (d - 1) * t ≠ 0) :
    repairedReserve s d t = t / s * normalizedReserve s d t := by
  unfold repairedReserve repairProfile liftReserve
  rw [repairAlpha_ratio d t hd ht]
  unfold normalizedReserve
  rw [div_pow, div_div_eq_mul_div]
  generalize hx : 3 * d + (d - 1) * t = x at hden ⊢
  field_simp [hs, hd, ht, hden]
  rw [← hx]
  ring

theorem repairedReserve_physical_size_bound (s d t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsize : (4 ≤ s ∧ (7 * s - 2) / 2 ≤ d) ∨
      (s = 1 ∧ 5 ≤ d) ∨ (s = 2 ∧ 7 ≤ d) ∨ (s = 3 ∧ 11 ≤ d)) :
    88 * t / (867 * s) ≤ repairedReserve s d t := by
  have hs : 1 ≤ s := by
    rcases hsize with h | h | h | h <;> rcases h with ⟨h1, h2⟩ <;> linarith
  have hd : 3 * s ≤ d := by
    rcases hsize with h | h | h | h <;> rcases h with ⟨h1, h2⟩ <;> linarith
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  have hdt : 0 ≤ (d - 1) * t := mul_nonneg (by linarith) ht
  rw [repairedReserve_normalization s d t (ne_of_gt hs0) (ne_of_gt hd0)
    (by linarith) (by linarith)]
  have hmain := mul_le_mul_of_nonneg_left
    (normalizedReserve_physical_size_bound s d t ht ht1 hsize)
    (div_nonneg ht (le_of_lt hs0))
  calc
    88 * t / (867 * s) = t / s * (88 / 867) := by ring
    _ ≤ _ := hmain

end PoissonReserve.Optimization
