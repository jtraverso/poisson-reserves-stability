module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# P5: the profile lies below the capacity reciprocal (coupled reader, 091755)

On a mesh cell `[l, h]` the reader fixes a reference `r > 0` and a capacity line `α + β z > 0`.
The tangent `T(z) = 2/r - (α + β z)/r² - g/(1 - g z)` is concave and below
`ψ(z) = 1/(α + β z) - g/(1 - g z)`. If the node values satisfy `y_l ≤ T(l)` and `y_h ≤ T(h)`,
the linear interpolation lies below `ψ` on the whole cell (`cell_sound`). The check is exact at
the final target, so transported nodes need no separate transport lemma.
-/

@[expose] public section


namespace PoissonReserve.Paper1

theorem tangent_le_recip {r K : ℝ} (hr : 0 < r) (hK : 0 < K) : 2 / r - K / r ^ 2 ≤ 1 / K := by
  have e : 1 / K - (2 / r - K / r ^ 2) = (K - r) ^ 2 / (K * r ^ 2) := by field_simp; ring
  have : 0 ≤ (K - r) ^ 2 / (K * r ^ 2) := by positivity
  linarith

/-- Convexity of `w ↦ 1/w` along a segment, in the form used for `g/(1 - g z)`. -/
theorem inv_chord {w1 w2 θ : ℝ} (h1 : 0 < w1) (h2 : 0 < w2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 / ((1 - θ) * w1 + θ * w2) ≤ (1 - θ) / w1 + θ / w2 := by
  have hw : 0 < (1 - θ) * w1 + θ * w2 := by
    rcases eq_or_lt_of_le hθ0 with h | h
    · subst h; simpa using h1
    · nlinarith
  have e : (1 - θ) / w1 + θ / w2 - 1 / ((1 - θ) * w1 + θ * w2) =
      θ * (1 - θ) * (w1 - w2) ^ 2 / (w1 * w2 * ((1 - θ) * w1 + θ * w2)) := by
    field_simp; ring
  have : 0 ≤ θ * (1 - θ) * (w1 - w2) ^ 2 / (w1 * w2 * ((1 - θ) * w1 + θ * w2)) := by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  linarith

/-- The tangent function of a cell. -/
noncomputable def tangentT (g r α β z : ℝ) : ℝ := 2 / r - (α + β * z) / r ^ 2 - g / (1 - g * z)

/-- **A cell certificate.** -/
theorem cell_sound {g r α β l h yl yh : ℝ} (hg : 0 ≤ g) (hr : 0 < r) (hlh : l < h)
    (hgl : 0 < 1 - g * l) (hgh : 0 < 1 - g * h)
    (hKl : 0 < α + β * l) (hKh : 0 < α + β * h)
    (hyl : yl ≤ tangentT g r α β l) (hyh : yh ≤ tangentT g r α β h)
    (z : ℝ) (hz0 : l ≤ z) (hz1 : z ≤ h) :
    yl + (yh - yl) / (h - l) * (z - l) ≤ 1 / (α + β * z) - g / (1 - g * z) := by
  set θ := (z - l) / (h - l) with hθ
  have hhl : 0 < h - l := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hhl.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hhl]; linarith
  have hz : z = (1 - θ) * l + θ * h := by rw [hθ]; field_simp; ring
  have hinterp : yl + (yh - yl) / (h - l) * (z - l) = (1 - θ) * yl + θ * yh := by
    rw [hθ]; field_simp; ring
  -- concavity of the tangent function
  have hw : 1 - g * z = (1 - θ) * (1 - g * l) + θ * (1 - g * h) := by rw [hz]; ring
  have hchord := inv_chord hgl hgh hθ0 hθ1
  rw [← hw] at hchord
  have hgz : g / (1 - g * z) ≤ (1 - θ) * (g / (1 - g * l)) + θ * (g / (1 - g * h)) := by
    have := mul_le_mul_of_nonneg_left hchord hg
    have e1 : g * (1 / (1 - g * z)) = g / (1 - g * z) := by ring
    have e2 : g * ((1 - θ) / (1 - g * l) + θ / (1 - g * h)) =
        (1 - θ) * (g / (1 - g * l)) + θ * (g / (1 - g * h)) := by ring
    linarith
  have hT : (1 - θ) * tangentT g r α β l + θ * tangentT g r α β h ≤ tangentT g r α β z := by
    unfold tangentT
    have e : (1 - θ) * (2 / r - (α + β * l) / r ^ 2) + θ * (2 / r - (α + β * h) / r ^ 2) =
        2 / r - (α + β * z) / r ^ 2 := by rw [hz]; ring
    nlinarith [e, hgz]
  have hK : 0 < α + β * z := by
    have : α + β * z = (1 - θ) * (α + β * l) + θ * (α + β * h) := by rw [hz]; ring
    rw [this]
    rcases eq_or_lt_of_le hθ0 with h0 | h0
    · rw [← h0]; simpa using hKl
    · have : 0 ≤ 1 - θ := by linarith
      positivity
  have htan : tangentT g r α β z ≤ 1 / (α + β * z) - g / (1 - g * z) := by
    unfold tangentT
    have := tangent_le_recip hr hK
    linarith
  rw [hinterp]
  have hy : (1 - θ) * yl + θ * yh ≤ (1 - θ) * tangentT g r α β l + θ * tangentT g r α β h := by
    have : 0 ≤ 1 - θ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hyl this, mul_le_mul_of_nonneg_left hyh hθ0]
  linarith

/-! ## Exact rational check of a cell -/

/-- Rational version of `tangentT`. -/
def tangentQ (g r α β z : ℚ) : ℚ := 2 / r - (α + β * z) / r ^ 2 - g / (1 - g * z)

/-- The cell test the kernel evaluates. -/
def cellOK (g r α β l h yl yh : ℚ) : Bool :=
  decide (0 ≤ g) && decide (0 < r) && decide (l < h) && decide (0 < 1 - g * h) &&
    decide (0 < 1 - g * l) && decide (0 < α + β * l) && decide (0 < α + β * h) &&
    decide (yl ≤ tangentQ g r α β l) && decide (yh ≤ tangentQ g r α β h)

theorem cellOK_sound {g r α β l h yl yh : ℚ} (hc : cellOK g r α β l h yl yh = true)
    (z : ℝ) (hz0 : (l : ℝ) ≤ z) (hz1 : z ≤ h) :
    (yl : ℝ) + ((yh : ℝ) - yl) / ((h : ℝ) - l) * (z - l) ≤
      1 / ((α : ℝ) + β * z) - g / (1 - g * z) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, hr⟩, hlh⟩, hgh⟩, hgl⟩, hKl⟩, hKh⟩, hyl⟩, hyh⟩ := hc
  have cast_tan : ∀ w : ℚ, 0 < 1 - g * w →
      ((tangentQ g r α β w : ℚ) : ℝ) = tangentT g r α β w := by
    intro w hw
    have hw' : (1 : ℝ) - g * w ≠ 0 := by
      have : (0 : ℝ) < 1 - g * w := by exact_mod_cast hw
      exact this.ne'
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold tangentQ tangentT; push_cast; ring
  apply cell_sound (r := r) (by exact_mod_cast hg) (by exact_mod_cast hr) (by exact_mod_cast hlh)
    (by exact_mod_cast hgl) (by exact_mod_cast hgh) (by exact_mod_cast hKl) (by exact_mod_cast hKh)
    _ _ z hz0 hz1
  · rw [← cast_tan l hgl]; exact_mod_cast hyl
  · rw [← cast_tan h hgh]; exact_mod_cast hyh

end PoissonReserve.Paper1
