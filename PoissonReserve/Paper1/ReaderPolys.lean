module

public import PoissonReserve.Paper1.ReaderChecks

/-!
# P5: the polynomials of the coupled reader (`profile_polynomials`, 091755)

On a segment where the profile is `a + b t` and the hinges `(c, lo)` already passed are known,
the reader checks three polynomials in `t`:

* `integral`: `I(t) + A0 t - A1`,
* `tail_t`: the slack `G(x, t)` at `x = t`,
* `tail_u`: the slack `G(x, t)` at `x = u = 1/S₀`,

with `G(x,t) = I(t) + A0 t - A1 + x (B1 - B0 t) + x t (A/2 - err t/2)
  + x² ((A - a - b t)/6 - err t/2) - x² (neg t - mom)/8 - x³ neg/24 - C x² (t + x)(u₀ + u₁ t)`.

`Ipoly_eval`, `tailT_eval`, `tailU_eval` identify the coefficient lists; `slack_all_x` uses the
endpoint principle to give `G(x, t) ≥ 0` for every `0 ≤ x ≤ min(t, u)`.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-- Sum of a list of coefficient lists. -/
def sumP : List (List ℚ) → List ℚ
  | [] => []
  | p :: ps => addP p (sumP ps)

theorem evalP_sumP (x : ℝ) : ∀ ps, evalP (sumP ps) x = (ps.map fun p => evalP p x).sum
  | [] => by simp [sumP, evalP]
  | p :: ps => by simp [sumP, evalP_addP, evalP_sumP x ps]

/-- `c (t - lo)³ / 6`. -/
def hingeCube (c lo : ℚ) : List ℚ := [-c * lo ^ 3 / 6, c * lo ^ 2 / 2, -c * lo / 2, c / 6]

theorem hingeCube_eval (c lo : ℚ) (t : ℝ) :
    evalP (hingeCube c lo) t = (c : ℝ) * (t - lo) ^ 3 / 6 := by
  simp only [hingeCube, evalP]; push_cast; ring

/-- The integrated convolution on a segment where every listed hinge is active. -/
def Ipoly (A B : ℚ) (hs : List (ℚ × ℚ)) : List ℚ :=
  addP [0, 0, A / 2, B / 6] (sumP (hs.map fun p => hingeCube p.1 p.2))

/-- Real hinge list. -/
def realH (hs : List (ℚ × ℚ)) : List (ℝ × ℝ) := hs.map fun p => ((p.1 : ℝ), (p.2 : ℝ))

theorem Ipoly_eval (A B : ℚ) (hs : List (ℚ × ℚ)) (t : ℝ) (ht : ∀ p ∈ hs, (p.2 : ℝ) ≤ t) :
    evalP (Ipoly A B hs) t = intH A B (realH hs) t := by
  unfold Ipoly intH realH
  rw [evalP_addP, evalP_sumP]
  have h1 : evalP [0, 0, A / 2, B / 6] t = (A : ℝ) * t ^ 2 / 2 + B * t ^ 3 / 6 := by
    simp only [evalP]; push_cast; ring
  rw [h1, List.map_map, List.map_map]
  congr 1
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp, hingeCube_eval]
  rw [max_eq_right (by linarith [ht p hp])]

/-- `max 0 (t - lo) = t - lo` once the hinge is passed. -/
theorem hingeVal_active (hs : List (ℚ × ℚ)) (t : ℝ) (ht : ∀ p ∈ hs, (p.2 : ℝ) ≤ t) :
    hingeVal (realH hs) t = (hs.map fun p => (p.1 : ℝ) * (t - p.2)).sum := by
  unfold hingeVal realH
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp]
  rw [max_eq_right (by linarith [ht p hp])]

/-! ## The slack and its coefficient lists -/

/-- The reader's slack with the bonus written as `A0 t - A1 + x (B1 - B0 t)`. -/
noncomputable def slackG (I0 A a b err neg mom A0 A1 B0 B1 C u0 u1 x t : ℝ) : ℝ :=
  I0 + A0 * t - A1 + x * (B1 - B0 * t) + x * t * (A / 2 - err * t / 2) +
    x ^ 2 * ((A - (a + b * t)) / 6 - err * t / 2) - x ^ 2 * (neg * t - mom) / 8 -
    x ^ 3 * neg / 24 - C * x ^ 2 * (t + x) * (u0 + u1 * t)

/-- `integral`: `I(t) + A0 t - A1`. -/
def integralP (I : List ℚ) (A0 A1 : ℚ) : List ℚ := addP I [-A1, A0]

theorem integralP_eval (I : List ℚ) (A0 A1 : ℚ) (t : ℝ) :
    evalP (integralP I A0 A1) t = evalP I t + A0 * t - A1 := by
  simp only [integralP, evalP_addP, evalP]; push_cast; ring

/-- `tail_t` (reader: `p[1] += B1`, `p[2] += A/2 - B0 + (A-a)/6 + moment/8`, ...). -/
def tailTP (I : List ℚ) (A a b err neg mom A0 A1 B0 B1 C u0 u1 : ℚ) : List ℚ :=
  addP I [-A1, A0 + B1, A / 2 - B0 + (A - a) / 6 + mom / 8,
    -(err + b / 6 + 2 * C * u0 + neg / 6), -(2 * C * u1)]

theorem tailTP_eval (I : List ℚ) (A a b err neg mom A0 A1 B0 B1 C u0 u1 : ℚ) (t : ℝ) :
    evalP (tailTP I A a b err neg mom A0 A1 B0 B1 C u0 u1) t =
      slackG (evalP I t) A a b err neg mom A0 A1 B0 B1 C u0 u1 t t := by
  simp only [tailTP, evalP_addP, evalP, slackG]; push_cast; ring

/-- `tail_u` at `x = u`. -/
def tailUP (I : List ℚ) (A a b err neg mom A0 A1 B0 B1 C u0 u1 u : ℚ) : List ℚ :=
  addP I [-A1 + u * B1 + u ^ 2 * ((A - a) / 6 + mom / 8) - C * u ^ 3 * u0 - u ^ 3 * neg / 24,
    A0 + u * (A / 2 - B0) - u ^ 2 * (b / 6 + err / 2 + neg / 8) - C * u ^ 2 * (u0 + u * u1),
    -(u * err / 2 + C * u ^ 2 * u1)]

theorem tailUP_eval (I : List ℚ) (A a b err neg mom A0 A1 B0 B1 C u0 u1 u : ℚ) (t : ℝ) :
    evalP (tailUP I A a b err neg mom A0 A1 B0 B1 C u0 u1 u) t =
      slackG (evalP I t) A a b err neg mom A0 A1 B0 B1 C u0 u1 u t := by
  simp only [tailUP, evalP_addP, evalP, slackG]; push_cast; ring

/-! ## From the two endpoints to every `x` -/

theorem slack_all_x {I0 A a b err neg mom A0 A1 B0 B1 C u0 u1 m x t : ℝ}
    (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hB1 : 0 ≤ B1) (hAe : B0 + err ≤ A / 2) (herr : 0 ≤ err)
    (hneg : 0 ≤ neg) (hC : 0 ≤ C) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1)
    (hI : 0 ≤ I0 + A0 * t - A1) (hm : 0 ≤ slackG I0 A a b err neg mom A0 A1 B0 B1 C u0 u1 m t)
    (hx0 : 0 ≤ x) (hxm : x ≤ m) :
    0 ≤ slackG I0 A a b err neg mom A0 A1 B0 B1 C u0 u1 x t := by
  set L := B1 - B0 * t + t * (A / 2 - err * t / 2) with hL
  set D := (A - (a + b * t)) / 6 - err * t / 2 - (neg * t - mom) / 8 - C * t * (u0 + u1 * t)
    with hD
  set V := neg / 24 + C * (u0 + u1 * t) with hV
  have hform : ∀ y, slackG I0 A a b err neg mom A0 A1 B0 B1 C u0 u1 y t =
      (I0 + A0 * t - A1) + L * y + D * y ^ 2 - V * y ^ 3 := by
    intro y; simp only [slackG, hL, hD, hV]; ring
  have hL0 : 0 ≤ L := by
    have h1 : A / 2 - err * t / 2 - B0 ≥ 0 := by nlinarith
    rw [hL]; nlinarith
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  rw [hform] at hm ⊢
  exact cubic_nonneg_of_endpoints _ L D V m x hL0 hV0 hx0 hxm hI hm

end PoissonReserve.Paper1
