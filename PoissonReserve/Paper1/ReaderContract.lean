module

public import PoissonReserve.Paper1.BankCharge
public import PoissonReserve.Paper1.CapacityStep
public import PoissonReserve.ReserveSpending

/-!
# P4: the scalar contract of the atlas reader (R027 §4–§6, R032 §2, R039)

For a piecewise affine profile `φ(t) = A + B t + Σ c_i (t - b_i)_+` (slopes of any sign) put
`W = Σ_{a<n} (n - a) φ(a/s)` and `I(t) = A t²/2 + B t³/6 + Σ c_i (t - b_i)_+³/6`.

* `hinge_sum_bounds`: `(X³ - X)/6 ≤ Σ_{i=1}^{n} i (X - i)_+ ≤ (X³ - X)/6 + (3X + 1)/24` (R027 (5)).
* `W_lower`: `x² W ≥ I(t) + x t A/2 + x² (A - φ(t))/6 - x² (neg t - mom)/8 - x³ neg/24`, with
  `x = 1/s`, `t = n/s` and `neg`, `mom` the downward slope jumps already passed (R039 reader).
* `factor_of_line`: the reader's `line` check `φ ≤ 1/k - g/(1 - g t)` with `K_a ≤ s k` and the
  `err` condition bound each factor `1 - 1/K_a` (R027 (6)).
* `degreeProfile_telescope`: `C_j(γ)` as a product of ratios.
* `reserve_of_slack`: if the reader's slack polynomial `F(x, t)` is nonnegative, then
  `((1 - A)^j)⁻¹ P_j e^{-α₀} ≤ C_j(g/s)`, the obligation of P2/P7.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1

/-! ## Hinge sums -/

theorem hinge_identity' (x f : ℝ) :
    (x - f) * (x - f + 1) * (x + 2 * f - 1) / 6 =
      (x ^ 3 - x) / 6 + f * (1 - f) * (3 * x + 1 - 2 * f) / 6 := by ring

theorem sum_tri_closed (X : ℝ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, ((i : ℝ) + 1) * (X - ((i : ℝ) + 1)) =
      X * m * (m + 1) / 2 - m * (m + 1) * (2 * m + 1) / 6
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, sum_tri_closed X m]; push_cast; ring

/-- Hinge sum in reflected form. -/
theorem hinge_reflect (n : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range n, ((n : ℝ) - a) * max 0 ((a : ℝ) - β) =
      ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * max 0 (((n : ℝ) - β) - ((i : ℝ) + 1)) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have h : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - i := by
    rw [show n - 1 - i = n - (i + 1) by omega, Nat.cast_sub (by omega)]; push_cast; ring
  rw [h]; congr 1
  · ring
  · congr 1; ring

theorem hinge_sum_bounds (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    let X := (n : ℝ) - β
    (0 ≤ X → (X ^ 3 - X) / 6 ≤ ∑ a ∈ Finset.range n, ((n : ℝ) - a) * max 0 ((a : ℝ) - β) ∧
      ∑ a ∈ Finset.range n, ((n : ℝ) - a) * max 0 ((a : ℝ) - β) ≤
        (X ^ 3 - X) / 6 + (3 * X + 1) / 24) ∧
    (X < 0 → ∑ a ∈ Finset.range n, ((n : ℝ) - a) * max 0 ((a : ℝ) - β) = 0) := by
  intro X
  rw [hinge_reflect]
  constructor
  · intro hX
    set m := ⌊X⌋₊ with hm
    have hmX : (m : ℝ) ≤ X := Nat.floor_le hX
    have hXm : X < m + 1 := Nat.lt_floor_add_one X
    have hmn : m ≤ n := by
      have : (m : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hsplit : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * max 0 (X - ((i : ℝ) + 1)) =
        ∑ i ∈ Finset.range m, ((i : ℝ) + 1) * (X - ((i : ℝ) + 1)) := by
      rw [show n = m + (n - m) by omega, Finset.sum_range_add]
      have h2 : ∑ i ∈ Finset.range (n - m), (((m + i : ℕ) : ℝ) + 1) *
          max 0 (X - (((m + i : ℕ) : ℝ) + 1)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [max_eq_left]; · ring
          push_cast; have : (0 : ℝ) ≤ i := by positivity
          linarith
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : ((i : ℝ) + 1) ≤ m := by
        have := Finset.mem_range.1 hi; exact_mod_cast this
      rw [max_eq_right (by linarith)]
    rw [hsplit, sum_tri_closed]
    set f := X - m with hf
    have hf0 : 0 ≤ f := by linarith
    have hf1 : f ≤ 1 := by linarith
    have hid : X * m * (m + 1) / 2 - m * (m + 1) * (2 * m + 1) / 6 =
        (X ^ 3 - X) / 6 + f * (1 - f) * (3 * X + 1 - 2 * f) / 6 := by
      rw [← hinge_identity']; rw [hf]; ring
    rw [hid]
    have hc : 0 ≤ 3 * X + 1 - 2 * f := by linarith
    have hff : f * (1 - f) ≤ 1 / 4 := by nlinarith [sq_nonneg (f - 1 / 2)]
    have hff0 : 0 ≤ f * (1 - f) := mul_nonneg hf0 (by linarith)
    have h1 : f * (1 - f) * (3 * X + 1 - 2 * f) ≤ 1 / 4 * (3 * X + 1) :=
      mul_le_mul hff (by linarith) hc (by norm_num)
    constructor
    · have : 0 ≤ f * (1 - f) * (3 * X + 1 - 2 * f) := mul_nonneg hff0 hc
      linarith
    · linarith
  · intro hX
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [max_eq_left]; · ring
    have : (0 : ℝ) ≤ i := by positivity
    linarith

theorem sum_cast_id : ∀ n : ℕ, ∑ a ∈ Finset.range n, (a : ℝ) = (n : ℝ) * (n - 1) / 2
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_cast_id n]; push_cast; ring

theorem sum_cast_sq : ∀ n : ℕ,
    ∑ a ∈ Finset.range n, (a : ℝ) ^ 2 = (n : ℝ) * (n - 1) * (2 * n - 1) / 6
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_cast_sq n]; push_cast; ring

/-! ## The profile and its integrated convolution -/

/-- Signed hinges `(c, b)`. -/
def hingeVal (hs : List (ℝ × ℝ)) (t : ℝ) : ℝ := (hs.map fun p => p.1 * max 0 (t - p.2)).sum

def phiH (A B : ℝ) (hs : List (ℝ × ℝ)) (t : ℝ) : ℝ := A + B * t + hingeVal hs t

def intH (A B : ℝ) (hs : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  A * t ^ 2 / 2 + B * t ^ 3 / 6 + (hs.map fun p => p.1 * max 0 (t - p.2) ^ 3 / 6).sum

/-- Downward jumps already passed at `t`, and their first moment. -/
def negH (hs : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (hs.map fun p => if p.1 < 0 ∧ p.2 ≤ t then -p.1 else 0).sum

def momH (hs : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (hs.map fun p => if p.1 < 0 ∧ p.2 ≤ t then -p.1 * p.2 else 0).sum

/-- One hinge. -/
theorem hinge_one (n : ℕ) (s c b : ℝ) (hs : 0 < s) (hb : 0 ≤ b) :
    c * max 0 ((n : ℝ) / s - b) ^ 3 / 6 - (1 / s) ^ 2 * c * max 0 ((n : ℝ) / s - b) / 6 -
      (if c < 0 ∧ b ≤ (n : ℝ) / s then
        -c * ((1 / s) ^ 2 * ((n : ℝ) / s - b) / 8 + (1 / s) ^ 3 / 24) else 0) ≤
    (1 / s) ^ 2 * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (c * max 0 ((a : ℝ) / s - b)) := by
  have hβ : 0 ≤ b * s := mul_nonneg hb hs.le
  obtain ⟨hpos, hneg⟩ := hinge_sum_bounds n (b * s) hβ
  have hmax : ∀ y : ℝ, max 0 (y / s - b) = max 0 (y - b * s) / s := by
    intro y
    rw [show y / s - b = (y - b * s) / s by field_simp]
    rcases le_total 0 (y - b * s) with h | h
    · rw [max_eq_right h, max_eq_right (div_nonneg h hs.le)]
    · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hs.le), zero_div]
  have hsum : ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (c * max 0 ((a : ℝ) / s - b)) =
      c / s * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * max 0 ((a : ℝ) - b * s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmax]; field_simp
  rw [hsum]
  set H := ∑ a ∈ Finset.range n, ((n : ℝ) - a) * max 0 ((a : ℝ) - b * s) with hH
  set X := (n : ℝ) - b * s with hX
  have hts : (n : ℝ) / s - b = X / s := by rw [hX]; field_simp
  rw [hts]
  rcases le_or_gt 0 X with h0 | h0
  · obtain ⟨hl, hu⟩ := hpos h0
    rw [max_eq_right (div_nonneg h0 hs.le)]
    have hbt : b ≤ X / s + b := by have := div_nonneg h0 hs.le; linarith
    have hs3 : (0 : ℝ) < s ^ 3 := by positivity
    by_cases hc : c < 0
    · rw [if_pos ⟨hc, by linarith⟩]
      have this0 : c / s * H ≥ c / s * ((X ^ 3 - X) / 6 + (3 * X + 1) / 24) :=
        mul_le_mul_of_nonpos_left hu (div_nonpos_of_nonpos_of_nonneg hc.le hs.le)
      have : (1 / s) ^ 2 * (c / s * H) ≥ (1 / s) ^ 2 * (c / s * ((X ^ 3 - X) / 6 + (3 * X + 1) / 24)) :=
        mul_le_mul_of_nonneg_left this0 (by positivity)
      have e : (1 / s) ^ 2 * (c / s * ((X ^ 3 - X) / 6 + (3 * X + 1) / 24)) =
          c * (X / s) ^ 3 / 6 - (1 / s) ^ 2 * c * (X / s) / 6 -
            -c * ((1 / s) ^ 2 * (X / s) / 8 + (1 / s) ^ 3 / 24) := by
        field_simp; (try ring)
      rw [← e]; linarith
    · rw [if_neg (fun h => hc h.1)]
      push Not at hc
      have this0 : c / s * ((X ^ 3 - X) / 6) ≤ c / s * H :=
        mul_le_mul_of_nonneg_left hl (div_nonneg hc hs.le)
      have : (1 / s) ^ 2 * (c / s * ((X ^ 3 - X) / 6)) ≤ (1 / s) ^ 2 * (c / s * H) :=
        mul_le_mul_of_nonneg_left this0 (by positivity)
      have e : (1 / s) ^ 2 * (c / s * ((X ^ 3 - X) / 6)) =
          c * (X / s) ^ 3 / 6 - (1 / s) ^ 2 * c * (X / s) / 6 - 0 := by
        field_simp; (try ring)
      linarith
  · rw [hneg h0, max_eq_left (div_nonpos_of_nonpos_of_nonneg h0.le hs.le)]
    have hXs : X / s < 0 := div_neg_of_neg_of_pos h0 hs
    have htX : (n : ℝ) / s = X / s + b := by linarith
    split_ifs with hh
    · exfalso; linarith [hh.2]
    · simp

/-- **Hinge lower bound for `W`** (R027 (5), R039 signed version). -/
theorem W_lower (A B : ℝ) (hs : List (ℝ × ℝ)) (hb : ∀ p ∈ hs, 0 ≤ p.2) (n : ℕ) (s : ℝ)
    (hs0 : 0 < s) :
    let x := 1 / s
    let t := (n : ℝ) / s
    intH A B hs t + x * t * (A / 2) + x ^ 2 * ((A - phiH A B hs t) / 6) -
      x ^ 2 * (negH hs t * t - momH hs t) / 8 - x ^ 3 * negH hs t / 24 ≤
    x ^ 2 * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * phiH A B hs ((a : ℝ) / s) := by
  intro x t
  -- affine part
  have hsum1 : ∑ a ∈ Finset.range n, ((n : ℝ) - a) = (n : ℝ) * (n + 1) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_cast_id]
    ring
  have hsum2 : ∑ a ∈ Finset.range n, ((n : ℝ) - a) * a = ((n : ℝ) ^ 3 - n) / 6 := by
    have e : ∑ a ∈ Finset.range n, ((n : ℝ) - a) * a =
        ∑ a ∈ Finset.range n, ((n : ℝ) * a - (a : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cast_id, sum_cast_sq]; ring
  -- decomposition of the sum
  have hdec : ∑ a ∈ Finset.range n, ((n : ℝ) - a) * phiH A B hs ((a : ℝ) / s) =
      A * ((n : ℝ) * (n + 1) / 2) + B / s * (((n : ℝ) ^ 3 - n) / 6) +
        ∑ a ∈ Finset.range n, ((n : ℝ) - a) * hingeVal hs ((a : ℝ) / s) := by
    rw [← hsum1, ← hsum2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [phiH]; ring
  -- the hinges, by induction on the list
  have hhinge : ∀ hs' : List (ℝ × ℝ), (∀ p ∈ hs', 0 ≤ p.2) →
      (hs'.map fun p => p.1 * max 0 (t - p.2) ^ 3 / 6).sum - x ^ 2 * hingeVal hs' t / 6 -
        (x ^ 2 * (negH hs' t * t - momH hs' t) / 8 + x ^ 3 * negH hs' t / 24) ≤
      x ^ 2 * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * hingeVal hs' ((a : ℝ) / s) := by
    intro hs' hb'
    induction hs' with
    | nil => simp [hingeVal, negH, momH]
    | cons p hs' ih =>
      have h1 := hinge_one n s p.1 p.2 hs0 (hb' p (by simp))
      have h2 := ih (fun q hq => hb' q (by simp [hq]))
      have hsplit : ∑ a ∈ Finset.range n, ((n : ℝ) - a) * hingeVal (p :: hs') ((a : ℝ) / s) =
          ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (p.1 * max 0 ((a : ℝ) / s - p.2)) +
            ∑ a ∈ Finset.range n, ((n : ℝ) - a) * hingeVal hs' ((a : ℝ) / s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hingeVal, List.map_cons, List.sum_cons]; ring
      rw [hsplit, mul_add]
      simp only [hingeVal, negH, momH, List.map_cons, List.sum_cons] at h2 ⊢
      have hite : (if p.1 < 0 ∧ p.2 ≤ t then -p.1 * (x ^ 2 * (t - p.2) / 8 + x ^ 3 / 24) else 0) =
          x ^ 2 * ((if p.1 < 0 ∧ p.2 ≤ t then -p.1 else 0) * t -
            (if p.1 < 0 ∧ p.2 ≤ t then -p.1 * p.2 else 0)) / 8 +
            x ^ 3 * (if p.1 < 0 ∧ p.2 ≤ t then -p.1 else 0) / 24 := by
        split_ifs <;> ring
      have h1' : p.1 * max 0 (t - p.2) ^ 3 / 6 - x ^ 2 * p.1 * max 0 (t - p.2) / 6 -
          (if p.1 < 0 ∧ p.2 ≤ t then -p.1 * (x ^ 2 * (t - p.2) / 8 + x ^ 3 / 24) else 0) ≤
          x ^ 2 * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * (p.1 * max 0 ((a : ℝ) / s - p.2)) := h1
      rw [hite] at h1'
      nlinarith [h1', h2]
  have hH := hhinge hs hb
  rw [hdec, mul_add, mul_add]
  have hx : x = 1 / s := rfl
  have ht : t = n / s := rfl
  have eA : x ^ 2 * (A * ((n : ℝ) * (n + 1) / 2)) = A * t ^ 2 / 2 + x * t * (A / 2) := by
    rw [hx, ht]; field_simp
  have eB : x ^ 2 * (B / s * (((n : ℝ) ^ 3 - n) / 6)) = B * t ^ 3 / 6 - x ^ 2 * (B * t) / 6 := by
    rw [hx, ht]; field_simp
  rw [eA, eB]
  simp only [intH, phiH]
  linarith

/-! ## One factor of the product -/

/-- **The `line` check bounds a factor** (R027 (6)). -/
theorem factor_of_line {s g a K k φv err : ℝ} (hs : 0 < s) (hg : 0 < g) (hg3 : 3 * g < 1)
    (ha : 0 ≤ a) (ha3 : a + 1 ≤ 3 * s) (hK1 : 1 ≤ K) (hk : 0 < k) (hKk : K ≤ s * k)
    (hline : φv ≤ 1 / k - g / (1 - g * (a / s))) (herr0 : 0 ≤ err)
    (herr : -φv * (g / (1 - 3 * g)) ≤ err) :
    1 - 1 / K ≤ (1 - g / (s - a * g)) * Real.exp (-((φv - err / s) / s)) := by
  have hsag : 0 < s - (a + 1) * g := by nlinarith
  have hsa : 0 < s - a * g := by nlinarith
  have hga : 0 < 1 - g * (a / s) := by
    rw [show 1 - g * (a / s) = (s - a * g) / s by field_simp]; positivity
  set v := g / (s - a * g) with hv
  have hv1 : 0 < 1 - v := by
    rw [hv, sub_pos, div_lt_one hsa]; nlinarith
  have hv0 : 0 ≤ v := div_nonneg hg.le hsa.le
  -- u = 1/K ≥ φ/s + v
  have hu : φv / s + v ≤ 1 / K := by
    have h1 : 1 / (s * k) ≤ 1 / K := one_div_le_one_div_of_le (by linarith) hKk
    have h2 : g / (1 - g * (a / s)) / s = v := by
      rw [hv]; field_simp
    have h3 : 1 / (s * k) = (1 / k) / s := by field_simp
    have h4 : φv / s ≤ (1 / k - g / (1 - g * (a / s))) / s := div_le_div_of_nonneg_right hline hs.le
    rw [sub_div, h2] at h4
    linarith
  -- φ/(1-v) ≥ φ - err/s
  have hkey : φv - err / s ≤ φv / (1 - v) := by
    rcases le_or_gt 0 φv with hφ | hφ
    · have : φv ≤ φv / (1 - v) := by
        rw [le_div_iff₀ hv1]; nlinarith
      have : 0 ≤ err / s := div_nonneg herr0 hs.le
      linarith
    · have hvv : v / (1 - v) ≤ g / (s * (1 - 3 * g)) := by
        have e : v / (1 - v) = g / (s - (a + 1) * g) := by
          have h1 : 1 - v = (s - (a + 1) * g) / (s - a * g) := by
            rw [hv, eq_div_iff hsa.ne', sub_mul, div_mul_cancel₀ _ hsa.ne']; ring
          rw [h1, hv, div_div_div_cancel_right₀ hsa.ne']
        rw [e]
        apply div_le_div_of_nonneg_left hg.le (by nlinarith); nlinarith
      have e2 : φv / (1 - v) = φv + φv * (v / (1 - v)) := by field_simp; (try ring)
      have h5 : -φv * (v / (1 - v)) ≤ -φv * (g / (s * (1 - 3 * g))) :=
        mul_le_mul_of_nonneg_left hvv (by linarith)
      have e3 : -φv * (g / (s * (1 - 3 * g))) = (-φv * (g / (1 - 3 * g))) / s := by
        field_simp
      have h6 : (-φv * (g / (1 - 3 * g))) / s ≤ err / s := div_le_div_of_nonneg_right herr hs.le
      rw [e2]; linarith
  have hy : 1 - 1 / K ≤ (1 - v) * (1 - (φv - err / s) / s) := by
    have : (1 - v) * ((φv - err / s) / s) ≤ (1 - v) * ((φv / (1 - v)) / s) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkey hs.le) hv1.le
    have e : (1 - v) * ((φv / (1 - v)) / s) = φv / s := by field_simp
    nlinarith
  calc 1 - 1 / K ≤ (1 - v) * (1 - (φv - err / s) / s) := hy
    _ ≤ (1 - v) * Real.exp (-((φv - err / s) / s)) := by
        apply mul_le_mul_of_nonneg_left _ hv1.le
        have := Real.add_one_le_exp (-((φv - err / s) / s)); linarith

/-! ## The reserve product as a product of ratios -/

theorem prod_ratio_tel (γ : ℝ) : ∀ m : ℕ, (∀ a ≤ m, 1 - (a : ℝ) * γ ≠ 0) →
    ∏ a ∈ Finset.range m, (1 - ((a : ℝ) + 1) * γ) / (1 - a * γ) = 1 - m * γ
  | 0, _ => by simp
  | m + 1, h => by
    rw [Finset.prod_range_succ, prod_ratio_tel γ m (fun a ha => h a (by omega))]
    have := h m (by omega)
    push_cast; field_simp

theorem degreeProfile_telescope (γ : ℝ) : ∀ n : ℕ, (∀ a ≤ n, 1 - (a : ℝ) * γ ≠ 0) →
    degreeProfile γ (n + 1) =
      ∏ a ∈ Finset.range n, ((1 - ((a : ℝ) + 1) * γ) / (1 - a * γ)) ^ (n - a)
  | 0, _ => by simp [degreeProfile]
  | n + 1, h => by
    rw [degreeProfile, Finset.prod_range_succ, ← degreeProfile,
      degreeProfile_telescope γ n (fun a ha => h a (by omega))]
    have hpow : ∏ a ∈ Finset.range (n + 1), ((1 - ((a : ℝ) + 1) * γ) / (1 - a * γ)) ^ (n + 1 - a) =
        (∏ a ∈ Finset.range (n + 1), ((1 - ((a : ℝ) + 1) * γ) / (1 - a * γ)) ^ (n - a)) *
          ∏ a ∈ Finset.range (n + 1), (1 - ((a : ℝ) + 1) * γ) / (1 - a * γ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha => ?_
      have := Finset.mem_range.1 ha
      rw [show n + 1 - a = (n - a) + 1 by omega, pow_succ]
    rw [hpow, prod_ratio_tel γ (n + 1) h, Finset.prod_range_succ, Nat.sub_self, pow_zero, mul_one]
    (try push_cast); (try ring)

/-! ## Assembly -/

/-- **Reserve from the reader's slack** (R027 §6, R032 §2, R039). -/
theorem reserve_of_slack (K : ℕ → ℝ) (kv : ℕ → ℝ) (A B : ℝ) (hs : List (ℝ × ℝ))
    (hb : ∀ p ∈ hs, 0 ≤ p.2) (n : ℕ) (s g err α Abank C u0 u1 : ℝ)
    (hs0 : 0 < s) (hg : 0 < g) (hg3 : 3 * g < 1) (hn : (n : ℝ) + 1 ≤ 2 * s)
    (hK1 : ∀ a < n, 1 ≤ K a) (hk : ∀ a < n, 0 < kv a) (hKk : ∀ a < n, K a ≤ s * kv a)
    (hline : ∀ a < n, phiH A B hs ((a : ℝ) / s) ≤ 1 / kv a - g / (1 - g * ((a : ℝ) / s)))
    (herr0 : 0 ≤ err) (herr : ∀ a < n, -phiH A B hs ((a : ℝ) / s) * (g / (1 - 3 * g)) ≤ err)
    (hA0 : 0 ≤ Abank) (hA1 : Abank < 1) (hC : 1 / (1 - Abank) ≤ C)
    (hA : Abank ≤ (1 / s) ^ 2 * (u0 + u1 * ((n : ℝ) / s)))
    (hF : let x := 1 / s
          let t := (n : ℝ) / s
          0 ≤ intH A B hs t + x * t * (A / 2 - err * t / 2) +
            x ^ 2 * ((A - phiH A B hs t) / 6 - err * t / 2) -
            x ^ 2 * (negH hs t * t - momH hs t) / 8 - x ^ 3 * negH hs t / 24 + α * x -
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
  -- ratios
  have hratio : ∀ a < n, (1 - ((a : ℝ) + 1) * γ) / (1 - a * γ) = 1 - g / (s - a * g) := by
    intro a ha
    have hsa : s - a * g ≠ 0 := by
      have : (a : ℝ) ≤ n := by exact_mod_cast ha.le
      nlinarith
    rw [hγ]; field_simp; (try ring)
  set y : ℕ → ℝ := fun a => (phiH A B hs ((a : ℝ) / s) - err / s) / s with hy
  have hfac : ∀ a < n, 1 - 1 / K a ≤ (1 - g / (s - a * g)) * Real.exp (-y a) := by
    intro a ha
    have ha3 : (a : ℝ) + 1 ≤ 3 * s := by
      have : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
      linarith
    exact factor_of_line hs0 hg hg3 (Nat.cast_nonneg a) ha3 (hK1 a ha) (hk a ha) (hKk a ha)
      (hline a ha) herr0 (herr a ha)
  -- product bound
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
  -- the exponent
  have hW := W_lower A B hs hb n s hs0
  simp only at hW
  have hY : ∑ a ∈ Finset.range n, ((n - a : ℕ) : ℝ) * y a =
      x * ∑ a ∈ Finset.range n, ((n : ℝ) - a) * phiH A B hs ((a : ℝ) / s) -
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
    rw [Nat.cast_sub this.le, hx]; field_simp; (try ring)
  -- bank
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
  -- the slack gives the exponent inequality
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
    set Wn := ∑ a ∈ Finset.range n, ((n : ℝ) - a) * phiH A B hs ((a : ℝ) / s)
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
  -- combine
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

end PoissonReserve.Paper1
