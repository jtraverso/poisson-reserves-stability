module

public import PoissonReserve.Paper1.ReaderContract

/-!
# P5: profiles with jumps (seamed integral, 09175)

At a price junction `u` the reader may let the profile jump: `φ = φ_c + Σ_k J_k 1[u_k ≤ ·]`,
with `φ_c` continuous piecewise affine.  The discrete sum of a step is the integral up to one
cell per jump (`step_sum_lower`):

`x² Σ_{a<n} (n - a) J 1[u ≤ a x] ≥ J (t - u)₊² / 2 - |J| x (t - u)₊ / 2`.

`reserve_of_slack_gen` is `reserve_of_slack` for any profile `φ` with a lower bound `Wlb` of the
weighted sum; `reserve_of_slack_jump` is the case `φ = φ_c + steps`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1

/-! ## One step -/

theorem sum_reflect_tri (N : ℕ) :
    ∑ k ∈ Finset.range N, ((N : ℝ) - k) = (N : ℝ) * (N + 1) / 2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_cast_id]
  ring

/-- The weighted count of the depths past a step. -/
theorem step_count (u : ℝ) (hu : 0 ≤ u) (n : ℕ) (s : ℝ) (hs0 : 0 < s) :
    ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (if u ≤ (a : ℝ) / s then (1 : ℝ) else 0) =
      ((n - ⌈u * s⌉₊ : ℕ) : ℝ) * ((n - ⌈u * s⌉₊ : ℕ) + 1) / 2 := by
  set a0 := ⌈u * s⌉₊ with ha0
  have hiff : ∀ a : ℕ, u ≤ (a : ℝ) / s ↔ a0 ≤ a := by
    intro a
    rw [le_div_iff₀ hs0, ha0, Nat.ceil_le]
  have e1 : ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (if u ≤ (a : ℝ) / s then (1 : ℝ) else 0) =
      ∑ a ∈ (Finset.range n).filter (fun a => a0 ≤ a), ((n : ℝ) - a) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a0 ≤ a
    · rw [if_pos ((hiff a).2 h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h ((hiff a).1 h')), if_neg h, mul_zero]
  rw [e1]
  have e2 : (Finset.range n).filter (fun a => a0 ≤ a) = Finset.Ico a0 n := by
    ext a; simp [Finset.mem_Ico, and_comm]
  rw [e2]
  rcases le_or_gt a0 n with h | h
  · rw [Finset.sum_Ico_eq_sum_range]
    have e3 : ∀ k ∈ Finset.range (n - a0), ((n : ℝ) - ((a0 + k : ℕ) : ℝ)) = ((n - a0 : ℕ) : ℝ) - k := by
      intro k _
      rw [Nat.cast_sub h]; push_cast; ring
    rw [Finset.sum_congr rfl e3, sum_reflect_tri]
  · rw [Finset.Ico_eq_empty_of_le h.le, Nat.sub_eq_zero_of_le h.le]
    simp

/-- **The sum of one step** against the weights `n - a`. -/
theorem step_sum_lower (u J : ℝ) (hu : 0 ≤ u) (n : ℕ) (s : ℝ) (hs0 : 0 < s) :
    J * (max 0 ((n : ℝ) / s - u)) ^ 2 / 2 - |J| * (1 / s) * max 0 ((n : ℝ) / s - u) / 2 ≤
      (1 / s) ^ 2 * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (J * if u ≤ (a : ℝ) / s then 1 else 0) := by
  have e0 : ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (J * if u ≤ (a : ℝ) / s then 1 else 0) =
      J * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (if u ≤ (a : ℝ) / s then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [e0, step_count u hu n s hs0]
  set a0 := ⌈u * s⌉₊ with ha0
  set N : ℕ := n - a0 with hN
  set y : ℝ := (n : ℝ) - u * s with hy
  have hx : 0 < 1 / s := by positivity
  have hty : (n : ℝ) / s - u = (1 / s) * y := by rw [hy]; field_simp
  rw [hty]
  have hc1 : u * s ≤ a0 := Nat.le_ceil _
  have hc2 : (a0 : ℝ) < u * s + 1 := Nat.ceil_lt_add_one (mul_nonneg hu hs0.le)
  -- `N ≤ y₊ < N + 1` up to the boundary case
  have hNle : (N : ℝ) ≤ max 0 y := by
    rcases le_or_gt a0 n with h | h
    · rw [hN, Nat.cast_sub h, hy]
      exact le_max_of_le_right (by linarith)
    · rw [hN, Nat.sub_eq_zero_of_le h.le]; simp
  have hyN : max 0 y < N + 1 := by
    rcases le_or_gt a0 n with h | h
    · have ha0n : (a0 : ℝ) ≤ n := by exact_mod_cast h
      rw [hN, Nat.cast_sub h]
      apply max_lt (by linarith)
      rw [hy]; linarith
    · rw [hN, Nat.sub_eq_zero_of_le h.le]
      apply max_lt (by norm_num)
      rw [hy]
      have : (n : ℝ) + 1 ≤ a0 := by exact_mod_cast h
      push_cast
      linarith
  have hmax : max 0 ((1 / s) * y) = (1 / s) * max 0 y := by
    rw [mul_max_of_nonneg _ _ hx.le, mul_zero]
  rw [hmax]
  set Y := max 0 y with hY
  have hY0 : 0 ≤ Y := le_max_left _ _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  -- `J N (N+1) ≥ J Y² - |J| Y`
  have key : J * Y ^ 2 - |J| * Y ≤ J * ((N : ℝ) * (N + 1)) := by
    rcases le_or_gt 0 J with hJ | hJ
    · rw [abs_of_nonneg hJ]
      have : Y * (Y - 1) ≤ (N : ℝ) * (N + 1) := by
        rcases le_or_gt 1 Y with h1 | h1
        · calc Y * (Y - 1) = (Y - 1) * Y := by ring
            _ ≤ (N : ℝ) * (N + 1) := mul_le_mul (by linarith) (by linarith) hY0 hN0
        · have : Y * (Y - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hY0 (by linarith)
          nlinarith
      nlinarith
    · rw [abs_of_neg hJ]
      have : (N : ℝ) * (N + 1) ≤ Y * (Y + 1) := mul_le_mul hNle (by linarith) (by linarith) hY0
      nlinarith
  have hx2 : 0 ≤ (1 / s) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left key hx2
  nlinarith [this]

/-! ## Lists of steps -/

/-- Steps `(u, J)`: the value `Σ J 1[u ≤ t]`. -/
def stepH (js : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (js.map fun p => p.2 * if p.1 ≤ t then 1 else 0).sum

/-- `Σ J (t - u)₊² / 2`. -/
def jumpQ (js : List (ℝ × ℝ)) (t : ℝ) : ℝ := (js.map fun p => p.2 * (max 0 (t - p.1)) ^ 2 / 2).sum

/-- `Σ |J| (t - u)₊ / 2`. -/
def jumpC (js : List (ℝ × ℝ)) (t : ℝ) : ℝ := (js.map fun p => |p.2| * max 0 (t - p.1) / 2).sum

theorem jumpC_nonneg (js : List (ℝ × ℝ)) (t : ℝ) : 0 ≤ jumpC js t := by
  unfold jumpC
  apply List.sum_nonneg
  intro y hy
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
  have := abs_nonneg p.2
  have := le_max_left 0 (t - p.1)
  positivity

theorem steps_sum_lower (js : List (ℝ × ℝ)) (hu : ∀ p ∈ js, 0 ≤ p.1) (n : ℕ) (s : ℝ)
    (hs0 : 0 < s) :
    jumpQ js ((n : ℝ) / s) - (1 / s) * jumpC js ((n : ℝ) / s) ≤
      (1 / s) ^ 2 * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * stepH js ((a : ℝ) / s) := by
  induction js with
  | nil => simp [jumpQ, jumpC, stepH]
  | cons p js ih =>
    have h1 := step_sum_lower p.1 p.2 (hu p (by simp)) n s hs0
    have h2 := ih (fun q hq => hu q (by simp [hq]))
    have e : ∑ a ∈ Finset.range n, ((n : ℝ) - a) * stepH (p :: js) ((a : ℝ) / s) =
        ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (p.2 * if p.1 ≤ (a : ℝ) / s then 1 else 0) +
        ∑ a ∈ Finset.range n, ((n : ℝ) - a) * stepH js ((a : ℝ) / s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [stepH, List.map_cons, List.sum_cons]; ring
    rw [e]
    simp only [jumpQ, jumpC, List.map_cons, List.sum_cons] at h2 ⊢
    nlinarith [h1, h2]

/-! ## The reserve from any profile -/

theorem reserve_of_slack_gen (K : ℕ → ℝ) (kv : ℕ → ℝ) (φ : ℝ → ℝ) (Wlb : ℝ)
    (n : ℕ) (s g err α Abank C u0 u1 : ℝ)
    (hs0 : 0 < s) (hg : 0 < g) (hg3 : 3 * g < 1) (hn : (n : ℝ) + 1 ≤ 2 * s)
    (hK1 : ∀ a < n, 1 ≤ K a) (hk : ∀ a < n, 0 < kv a) (hKk : ∀ a < n, K a ≤ s * kv a)
    (hline : ∀ a < n, φ ((a : ℝ) / s) ≤ 1 / kv a - g / (1 - g * ((a : ℝ) / s)))
    (herr0 : 0 ≤ err) (herr : ∀ a < n, -φ ((a : ℝ) / s) * (g / (1 - 3 * g)) ≤ err)
    (hA0 : 0 ≤ Abank) (hA1 : Abank < 1) (hC : 1 / (1 - Abank) ≤ C)
    (hA : Abank ≤ (1 / s) ^ 2 * (u0 + u1 * ((n : ℝ) / s)))
    (hW : Wlb ≤ (1 / s) ^ 2 * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * φ ((a : ℝ) / s))
    (hF : let x := 1 / s
          let t := (n : ℝ) / s
          0 ≤ Wlb - x * t * (err * t / 2) - x ^ 2 * (err * t / 2) + α * x -
            C * x ^ 2 * (t + x) * (u0 + u1 * t)) :
    ((1 - Abank) ^ (n + 1))⁻¹ * (uniformProduct K (n + 1) 0 * Real.exp (-α)) ≤
      degreeProfile (g / s) (n + 1) := by
  set x := 1 / s with hx
  set t := (n : ℝ) / s with ht
  have hx0 : 0 < x := by positivity
  set γ := g / s with hγ
  have hγa : ∀ a ≤ n, 1 - (a : ℝ) * γ ≠ 0 := by
    intro a ha
    have : (a : ℝ) ≤ n := by exact_mod_cast ha
    have : (a : ℝ) * γ < 1 := by
      rw [hγ, mul_div_assoc', div_lt_one hs0]; nlinarith
    linarith
  have hratio : ∀ a < n, (1 - ((a : ℝ) + 1) * γ) / (1 - a * γ) = 1 - g / (s - a * g) := by
    intro a ha
    have hsa : s - a * g ≠ 0 := by
      have : (a : ℝ) ≤ n := by exact_mod_cast ha.le
      nlinarith
    rw [hγ]; field_simp; (try ring)
  set y : ℕ → ℝ := fun a => (φ ((a : ℝ) / s) - err / s) / s with hy
  have hfac : ∀ a < n, 1 - 1 / K a ≤ (1 - g / (s - a * g)) * Real.exp (-y a) := by
    intro a ha
    have ha3 : (a : ℝ) + 1 ≤ 3 * s := by
      have : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
      linarith
    exact factor_of_line hs0 hg hg3 (Nat.cast_nonneg a) ha3 (hK1 a ha) (hk a ha) (hKk a ha)
      (hline a ha) herr0 (herr a ha)
  have hP : uniformProduct K (n + 1) 0 ≤
      degreeProfile γ (n + 1) * Real.exp (-∑ a ∈ Finset.range n, ((n - a : ℕ) : ℝ) * y a) := by
    rw [degreeProfile_telescope γ n hγa]
    have hU : uniformProduct K (n + 1) 0 = ∏ a ∈ Finset.range n, (1 - 1 / K a) ^ (n - a) := by
      unfold uniformProduct; rw [Nat.add_sub_cancel, Finset.range_eq_Ico]
    rw [hU, Real.exp_neg]
    rw [show (Real.exp (∑ a ∈ Finset.range n, ((n - a : ℕ) : ℝ) * y a))⁻¹ =
        ∏ a ∈ Finset.range n, (Real.exp (-y a)) ^ (n - a) by
      rw [← Real.exp_neg, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Real.exp_nat_mul]; congr 1; ring]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro a ha
      have := hK1 a (Finset.mem_range.1 ha)
      have : 0 ≤ 1 - 1 / K a := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact this
      positivity
    · intro a ha
      have ha := Finset.mem_range.1 ha
      rw [hratio a ha, ← mul_pow]
      have h0 : 0 ≤ 1 - 1 / K a := by
        rw [sub_nonneg, div_le_one (by linarith [hK1 a ha])]; exact hK1 a ha
      exact pow_le_pow_left₀ h0 (hfac a ha) _
  have hY : ∑ a ∈ Finset.range n, ((n - a : ℕ) : ℝ) * y a =
      x * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * φ ((a : ℝ) / s) -
        err * x ^ 2 * ((n : ℝ) * (n + 1) / 2) := by
    have hsum1 : ∑ a ∈ Finset.range n, ((n - a : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
      rw [Finset.sum_congr rfl fun a ha => Nat.cast_sub (Finset.mem_range.1 ha).le,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_cast_id]
      ring
    rw [Finset.mul_sum]
    rw [show err * x ^ 2 * ((n : ℝ) * (n + 1) / 2) =
        ∑ a ∈ Finset.range n, err * x ^ 2 * ((n - a : ℕ) : ℝ) by rw [← Finset.mul_sum, hsum1]]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.1 ha
    simp only [hy]
    rw [Nat.cast_sub this.le, hx]; field_simp
  have hbank : ((1 - Abank) ^ (n + 1))⁻¹ ≤ Real.exp (((n : ℝ) + 1) * (C * Abank)) := by
    have h1A : 0 < 1 - Abank := by linarith
    have hone : (1 - Abank)⁻¹ ≤ Real.exp (C * Abank) := by
      have e : (1 - Abank)⁻¹ = 1 + Abank * (1 / (1 - Abank)) := by field_simp; (try ring)
      rw [e]
      have : Abank * (1 / (1 - Abank)) ≤ C * Abank := by
        rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hC hA0
      have := Real.add_one_le_exp (C * Abank); linarith
    rw [← inv_pow]
    calc ((1 - Abank)⁻¹) ^ (n + 1) ≤ (Real.exp (C * Abank)) ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) hone _
      _ = Real.exp (((n : ℝ) + 1) * (C * Abank)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hexp : ((n : ℝ) + 1) * (C * Abank) - ∑ a ∈ Finset.range n, ((n - a : ℕ) : ℝ) * y a - α
      ≤ 0 := by
    rw [hY]
    have hnx : (n : ℝ) = t / x := by rw [ht, hx]; field_simp
    have hC0 : 0 ≤ C := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) hC
    have hbk : ((n : ℝ) + 1) * (C * Abank) ≤ ((n : ℝ) + 1) * (C * (x ^ 2 * (u0 + u1 * t))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hA hC0
    have e1 : ((n : ℝ) + 1) * (C * (x ^ 2 * (u0 + u1 * t))) =
        (C * x ^ 2 * (t + x) * (u0 + u1 * t)) / x := by
      rw [hnx]; field_simp
    have e2 : err * x ^ 2 * ((n : ℝ) * (n + 1) / 2) =
        (x * t * (err * t / 2) + x ^ 2 * (err * t / 2)) / x := by
      rw [hnx]; field_simp; (try ring)
    set Wn := ∑ a ∈ Finset.range n, ((n : ℝ) - a) * φ ((a : ℝ) / s)
    have e3 : x * Wn = (x ^ 2 * Wn) / x := by field_simp
    have e4 : α = (α * x) / x := by field_simp
    rw [e1] at hbk
    rw [e2, e3, e4] at *
    have key : C * x ^ 2 * (t + x) * (u0 + u1 * t) -
        (x ^ 2 * Wn - (x * t * (err * t / 2) + x ^ 2 * (err * t / 2))) - α * x ≤ 0 := by
      simp only at hF; nlinarith [hF, hW]
    have : (C * x ^ 2 * (t + x) * (u0 + u1 * t)) / x -
        ((x ^ 2 * Wn) / x - (x * t * (err * t / 2) + x ^ 2 * (err * t / 2)) / x) - (α * x) / x =
        (C * x ^ 2 * (t + x) * (u0 + u1 * t) -
          (x ^ 2 * Wn - (x * t * (err * t / 2) + x ^ 2 * (err * t / 2))) - α * x) / x := by
      field_simp
    have hdiv : (C * x ^ 2 * (t + x) * (u0 + u1 * t) -
        (x ^ 2 * Wn - (x * t * (err * t / 2) + x ^ 2 * (err * t / 2))) - α * x) / x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg key hx0.le
    linarith
  have hD0 : 0 ≤ degreeProfile γ (n + 1) := by
    unfold degreeProfile
    refine Finset.prod_nonneg fun l hl => ?_
    have := Finset.mem_range.1 hl
    have hl' : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
    have : (l : ℝ) * γ ≤ 1 := by
      rw [hγ, mul_div_assoc', div_le_one hs0]; nlinarith
    linarith
  have hUP0 : 0 ≤ uniformProduct K (n + 1) 0 := by
    unfold uniformProduct
    refine Finset.prod_nonneg fun a ha => ?_
    have := Finset.mem_Ico.1 ha
    have h1 := hK1 a (by omega)
    have : 0 ≤ 1 - 1 / K a := by rw [sub_nonneg, div_le_one (by linarith)]; exact h1
    positivity
  calc ((1 - Abank) ^ (n + 1))⁻¹ * (uniformProduct K (n + 1) 0 * Real.exp (-α))
      ≤ Real.exp (((n : ℝ) + 1) * (C * Abank)) *
          (degreeProfile γ (n + 1) *
            Real.exp (-∑ a ∈ Finset.range n, ((n - a : ℕ) : ℝ) * y a) * Real.exp (-α)) := by
        apply mul_le_mul hbank _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hP (by positivity)
    _ = degreeProfile γ (n + 1) * Real.exp (((n : ℝ) + 1) * (C * Abank) -
          ∑ a ∈ Finset.range n, ((n - a : ℕ) : ℝ) * y a - α) := by
        rw [sub_sub, sub_eq_add_neg, Real.exp_add, neg_add, Real.exp_add]; ring
    _ ≤ degreeProfile γ (n + 1) * 1 := by
        apply mul_le_mul_of_nonneg_left _ hD0
        exact Real.exp_le_one_iff.2 hexp
    _ = degreeProfile γ (n + 1) := mul_one _

/-- **The reserve from a profile with jumps.** -/
theorem reserve_of_slack_jump (K : ℕ → ℝ) (kv : ℕ → ℝ) (A B : ℝ) (hs : List (ℝ × ℝ))
    (js : List (ℝ × ℝ)) (hb : ∀ p ∈ hs, 0 ≤ p.2) (hju : ∀ p ∈ js, 0 ≤ p.1)
    (n : ℕ) (s g err α Abank C u0 u1 : ℝ)
    (hs0 : 0 < s) (hg : 0 < g) (hg3 : 3 * g < 1) (hn : (n : ℝ) + 1 ≤ 2 * s)
    (hK1 : ∀ a < n, 1 ≤ K a) (hk : ∀ a < n, 0 < kv a) (hKk : ∀ a < n, K a ≤ s * kv a)
    (hline : ∀ a < n, phiH A B hs ((a : ℝ) / s) + stepH js ((a : ℝ) / s) ≤
      1 / kv a - g / (1 - g * ((a : ℝ) / s)))
    (herr0 : 0 ≤ err)
    (herr : ∀ a < n, -(phiH A B hs ((a : ℝ) / s) + stepH js ((a : ℝ) / s)) * (g / (1 - 3 * g)) ≤ err)
    (hA0 : 0 ≤ Abank) (hA1 : Abank < 1) (hC : 1 / (1 - Abank) ≤ C)
    (hA : Abank ≤ (1 / s) ^ 2 * (u0 + u1 * ((n : ℝ) / s)))
    (hF : let x := 1 / s
          let t := (n : ℝ) / s
          0 ≤ intH A B hs t + jumpQ js t - x * jumpC js t + x * t * (A / 2 - err * t / 2) +
            x ^ 2 * ((A - phiH A B hs t) / 6 - err * t / 2) -
            x ^ 2 * (negH hs t * t - momH hs t) / 8 - x ^ 3 * negH hs t / 24 + α * x -
            C * x ^ 2 * (t + x) * (u0 + u1 * t)) :
    ((1 - Abank) ^ (n + 1))⁻¹ * (uniformProduct K (n + 1) 0 * Real.exp (-α)) ≤
      degreeProfile (g / s) (n + 1) := by
  have hW1 := W_lower A B hs hb n s hs0
  simp only at hW1
  have hW2 := steps_sum_lower js hju n s hs0
  refine reserve_of_slack_gen K kv (fun z => phiH A B hs z + stepH js z)
    (intH A B hs ((n : ℝ) / s) + (1 / s) * ((n : ℝ) / s) * (A / 2) +
      (1 / s) ^ 2 * ((A - phiH A B hs ((n : ℝ) / s)) / 6) -
      (1 / s) ^ 2 * (negH hs ((n : ℝ) / s) * ((n : ℝ) / s) - momH hs ((n : ℝ) / s)) / 8 -
      (1 / s) ^ 3 * negH hs ((n : ℝ) / s) / 24 +
      (jumpQ js ((n : ℝ) / s) - (1 / s) * jumpC js ((n : ℝ) / s)))
    n s g err α Abank C u0 u1 hs0 hg hg3 hn hK1 hk hKk hline herr0 herr hA0 hA1 hC hA ?_ ?_
  · have e : ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (phiH A B hs ((a : ℝ) / s) + stepH js ((a : ℝ) / s)) =
        ∑ a ∈ Finset.range n, ((n : ℝ) - a) * phiH A B hs ((a : ℝ) / s) +
        ∑ a ∈ Finset.range n, ((n : ℝ) - a) * stepH js ((a : ℝ) / s) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [e, mul_add]
    linarith
  · simp only at hF ⊢
    linarith

end PoissonReserve.Paper1
