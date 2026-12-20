module

public import PoissonReserve.Paper1.ReaderContract
public import PoissonReserve.Paper1.Bernstein

/-!
# P5: meaning of the reader's sign checks

* `line_of_poly`: the `line` polynomial `(1 - g t)(1 - φ k) - g k ≥ 0` with `k > 0` and
  `1 - g t > 0` gives `φ ≤ 1/k - g/(1 - g t)` (R032 §2).
* `endpoint_principle`: for `P(x) = I + L x + D x² - V x³` with `L, V ≥ 0`,
  `P(u θ) ≥ (1 - θ²) P(0) + θ² P(u)` on `0 ≤ θ ≤ 1` (R032 §1, any sign of `D`).
* `cubic_nonneg_of_endpoints`: hence nonnegativity at the two endpoints suffices.
* `line_poly_eval`: the reader's coefficient list evaluates to the `line` expression.
-/

@[expose] public section


namespace PoissonReserve.Paper1

theorem line_of_poly {g t k φv : ℝ} (hk : 0 < k) (hgt : 0 < 1 - g * t)
    (hp : 0 ≤ (1 - g * t) * (1 - φv * k) - g * k) : φv ≤ 1 / k - g / (1 - g * t) := by
  have h : g * k ≤ (1 - g * t) * (1 - φv * k) := by linarith
  have e : 1 / k - g / (1 - g * t) - φv = ((1 - g * t) * (1 - φv * k) - g * k) / (k * (1 - g * t)) := by
    field_simp; ring
  have : 0 ≤ 1 / k - g / (1 - g * t) - φv := by rw [e]; positivity
  linarith

theorem endpoint_principle (I L D V u θ : ℝ) (hL : 0 ≤ L) (hV : 0 ≤ V) (hu : 0 ≤ u)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ ^ 2) * I + θ ^ 2 * (I + L * u + D * u ^ 2 - V * u ^ 3) ≤
      I + L * (u * θ) + D * (u * θ) ^ 2 - V * (u * θ) ^ 3 := by
  have hid : I + L * (u * θ) + D * (u * θ) ^ 2 - V * (u * θ) ^ 3 -
      ((1 - θ ^ 2) * I + θ ^ 2 * (I + L * u + D * u ^ 2 - V * u ^ 3)) =
      L * u * θ * (1 - θ) + V * u ^ 3 * θ ^ 2 * (1 - θ) := by ring
  have h1 : 0 ≤ L * u * θ * (1 - θ) := by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  have h2 : 0 ≤ V * u ^ 3 * θ ^ 2 * (1 - θ) := by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  linarith

theorem cubic_nonneg_of_endpoints (I L D V u x : ℝ) (hL : 0 ≤ L) (hV : 0 ≤ V) (hx0 : 0 ≤ x)
    (hxu : x ≤ u) (h0 : 0 ≤ I) (hu : 0 ≤ I + L * u + D * u ^ 2 - V * u ^ 3) :
    0 ≤ I + L * x + D * x ^ 2 - V * x ^ 3 := by
  rcases eq_or_lt_of_le (hx0.trans hxu) with hu0 | hu0
  · have hx : x = 0 := by linarith
    subst hx; simpa using h0
  · have hθ := endpoint_principle I L D V u (x / u) hL hV hu0.le (div_nonneg hx0 hu0.le)
      ((div_le_one hu0).2 hxu)
    rw [mul_div_cancel₀ _ hu0.ne'] at hθ
    have hθ2 : 0 ≤ 1 - (x / u) ^ 2 := by
      have : x / u ≤ 1 := (div_le_one hu0).2 hxu
      have : 0 ≤ x / u := div_nonneg hx0 hu0.le
      nlinarith
    have : 0 ≤ (1 - (x / u) ^ 2) * I + (x / u) ^ 2 * (I + L * u + D * u ^ 2 - V * u ^ 3) := by
      positivity
    linarith

/-- The reader's `line` coefficients (R039 `verify`). -/
def linePoly (G aa bb cc d : ℚ) : List ℚ :=
  [1 - G * aa - cc * aa, -G - G * bb - (cc * bb + d * aa) + G * cc * aa,
    -d * bb + G * (cc * bb + d * aa), G * d * bb]

theorem linePoly_eval (G aa bb cc d : ℚ) (t : ℝ) :
    evalP (linePoly G aa bb cc d) t =
      (1 - G * t) * (1 - (cc + d * t) * (aa + bb * t)) - G * (aa + bb * t) := by
  simp only [linePoly, evalP]; push_cast; ring

/-- **A certified `line` check bounds the profile by the capacity line.** -/
theorem line_check_sound {G aa bb cc d l h : ℚ} {f : ℕ}
    (hc : certRec f (linePoly G aa bb cc d) l h = true) (hlh : l ≤ h)
    (t : ℝ) (hlt : (l : ℝ) ≤ t) (hth : t ≤ h) (hk : 0 < (aa : ℝ) + bb * t)
    (hgt : 0 < 1 - (G : ℝ) * t) :
    (cc : ℝ) + d * t ≤ 1 / ((aa : ℝ) + bb * t) - G / (1 - G * t) := by
  have := certRec_sound f hc hlh t hlt hth
  rw [linePoly_eval] at this
  exact line_of_poly hk hgt (by linarith)

end PoissonReserve.Paper1
