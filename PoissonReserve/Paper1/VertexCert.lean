module

public import PoissonReserve.Paper1.ProfileCert

/-!
# Vertex certificates: a convex combination of profile certificates

The capacity intercept of a price line is affine in the densities and the rank, so on a box it is
a convex combination of its values at the vertices.  The coupled reader (091755) certifies each
vertex with its own profile, with the same cells, tangent references and slopes; only the
intercepts `α_v` and the profiles `φ_v` change.  Every hypothesis of `reserve_of_slack` is
linear in the profile data once the reciprocal is replaced by its tangent
`2/r - y/r² ≤ 1/y`:

* the cell inequality `φ_v(z) ≤ 2/r - (α_v + β z)/r² - g/(1 - g z)` (`cellGood_tangent`);
* the error bound and the slack, linear in `(A, B, hinges, err, α)` (`slackF_mix`).

`reserve_of_vertices` combines vertex data with weights `w_v ≥ 0`, `Σ w_v = 1`, for a capacity
below `s Σ w_v (α_v + β z)`; `cert_sound_vertices` is the version for certificates.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1

/-! ## The tangent form of a cell -/

theorem cell_tangent {g r α β l h yl yh : ℝ} (hg : 0 ≤ g) (hlh : l < h)
    (hgl : 0 < 1 - g * l) (hgh : 0 < 1 - g * h)
    (hyl : yl ≤ tangentT g r α β l) (hyh : yh ≤ tangentT g r α β h)
    (z : ℝ) (hz0 : l ≤ z) (hz1 : z ≤ h) :
    yl + (yh - yl) / (h - l) * (z - l) ≤ tangentT g r α β z := by
  set θ := (z - l) / (h - l) with hθ
  have hhl : 0 < h - l := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hhl.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hhl]; linarith
  have hz : z = (1 - θ) * l + θ * h := by rw [hθ]; field_simp; ring
  have hinterp : yl + (yh - yl) / (h - l) * (z - l) = (1 - θ) * yl + θ * yh := by
    rw [hθ]; field_simp; ring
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
  rw [hinterp]
  have h1 : 0 ≤ 1 - θ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hyl h1, mul_le_mul_of_nonneg_left hyh hθ0]

theorem cellGood_tangent {g S0 A B err : ℚ} {hs : List (ℚ × ℚ)} {c : Cell}
    (hc : cellGood g S0 A B err hs c = true) (z : ℝ) (hz0 : (c.l : ℝ) ≤ z) (hz1 : z ≤ c.h) :
    phiH A B (realH hs) z ≤ tangentT g c.r c.α c.β z ∧ (0 : ℝ) < c.r := by
  have hlt := cellGood_lt hc
  simp only [cellGood, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hcell, hno⟩, -⟩, -⟩, -⟩, -⟩ := hc
  have hlt' : (c.l : ℝ) < c.h := by exact_mod_cast hlt
  have hno' : ∀ p ∈ hs, (p.2 : ℝ) ≤ c.l ∨ (c.h : ℝ) ≤ p.2 := by
    intro p hp
    rcases hno p hp with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hint := phiH_interp A B hs c.l c.h hlt' hno' z hz0 hz1
  have hφl := phiQ_cast A B hs c.l
  have hφh := phiQ_cast A B hs c.h
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hcell
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, hr⟩, -⟩, hgh⟩, hgl⟩, -⟩, -⟩, hyl⟩, hyh⟩ := hcell
  have cast_tan : ∀ w : ℚ, 0 < 1 - g * w →
      ((tangentQ g c.r c.α c.β w : ℚ) : ℝ) = tangentT g c.r c.α c.β w := by
    intro w hw
    have hw' : (1 : ℝ) - g * w ≠ 0 := by
      have : (0 : ℝ) < 1 - g * w := by exact_mod_cast hw
      exact this.ne'
    have hr' : (c.r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold tangentQ tangentT; push_cast; ring
  refine ⟨?_, by exact_mod_cast hr⟩
  rw [hint, ← hφl, ← hφh]
  apply cell_tangent (by exact_mod_cast hg) hlt' (by exact_mod_cast hgl) (by exact_mod_cast hgh)
    _ _ z hz0 hz1
  · rw [← cast_tan c.l hgl]; exact_mod_cast hyl
  · rw [← cast_tan c.h hgh]; exact_mod_cast hyh

/-- Every cell of a tiling list passes the test. -/
theorem cellsFrom_all (ok : Cell → Bool) :
    ∀ (cs : List Cell) (s : ℚ), cellsFrom ok s cs = true → ∀ d ∈ cs, ok d = true
  | [], _, h => by simp [cellsFrom] at h
  | [c], _, h => by
    simp only [cellsFrom, Bool.and_eq_true] at h
    intro e he; simp at he; rw [he]; exact h.2
  | c :: c' :: rest, _, h => by
    simp only [cellsFrom, Bool.and_eq_true] at h
    intro e he
    rcases List.mem_cons.1 he with he | he
    · rw [he]; exact h.1.2
    · exact cellsFrom_all ok (c' :: rest) c.h h.2 e he

/-! ## Mixtures of hinge lists -/

def scaleH (w : ℝ) (hs : List (ℝ × ℝ)) : List (ℝ × ℝ) := hs.map fun p => (w * p.1, p.2)

/-- The cubic part of `intH`. -/
def cubH (hs : List (ℝ × ℝ)) (t : ℝ) : ℝ := (hs.map fun p => p.1 * max 0 (t - p.2) ^ 3 / 6).sum

theorem intH_cub (A B : ℝ) (hs : List (ℝ × ℝ)) (t : ℝ) :
    intH A B hs t = A * t ^ 2 / 2 + B * t ^ 3 / 6 + cubH hs t := rfl

theorem hingeVal_scale (w : ℝ) (hs : List (ℝ × ℝ)) (t : ℝ) :
    hingeVal (scaleH w hs) t = w * hingeVal hs t := by
  induction hs with
  | nil => simp [hingeVal, scaleH]
  | cons p hs ih =>
    simp only [hingeVal, scaleH, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem cubH_scale (w : ℝ) (hs : List (ℝ × ℝ)) (t : ℝ) : cubH (scaleH w hs) t = w * cubH hs t := by
  induction hs with
  | nil => simp [cubH, scaleH]
  | cons p hs ih =>
    simp only [cubH, scaleH, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem negH_scale {w : ℝ} (hw : 0 ≤ w) (hs : List (ℝ × ℝ)) (t : ℝ) :
    negH (scaleH w hs) t = w * negH hs t := by
  induction hs with
  | nil => simp [negH, scaleH]
  | cons p hs ih =>
    simp only [negH, scaleH, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    congr 1
    rcases hw.eq_or_lt with h0 | h0
    · subst h0; simp
    · by_cases hp : p.1 < 0 ∧ p.2 ≤ t
      · have : w * p.1 < 0 ∧ p.2 ≤ t := ⟨mul_neg_of_pos_of_neg h0 hp.1, hp.2⟩
        rw [if_pos this, if_pos hp]; ring
      · have : ¬ (w * p.1 < 0 ∧ p.2 ≤ t) := by
          rintro ⟨h1, h2⟩
          exact hp ⟨neg_of_mul_neg_right h1 h0.le, h2⟩
        rw [if_neg this, if_neg hp]; ring

theorem momH_scale {w : ℝ} (hw : 0 ≤ w) (hs : List (ℝ × ℝ)) (t : ℝ) :
    momH (scaleH w hs) t = w * momH hs t := by
  induction hs with
  | nil => simp [momH, scaleH]
  | cons p hs ih =>
    simp only [momH, scaleH, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    congr 1
    rcases hw.eq_or_lt with h0 | h0
    · subst h0; simp
    · by_cases hp : p.1 < 0 ∧ p.2 ≤ t
      · have : w * p.1 < 0 ∧ p.2 ≤ t := ⟨mul_neg_of_pos_of_neg h0 hp.1, hp.2⟩
        rw [if_pos this, if_pos hp]; ring
      · have : ¬ (w * p.1 < 0 ∧ p.2 ≤ t) := by
          rintro ⟨h1, h2⟩
          exact hp ⟨neg_of_mul_neg_right h1 h0.le, h2⟩
        rw [if_neg this, if_neg hp]; ring

theorem hingeVal_app (a b : List (ℝ × ℝ)) (t : ℝ) :
    hingeVal (a ++ b) t = hingeVal a t + hingeVal b t := by
  simp [hingeVal, List.map_append, List.sum_append]

theorem cubH_app (a b : List (ℝ × ℝ)) (t : ℝ) : cubH (a ++ b) t = cubH a t + cubH b t := by
  simp [cubH, List.map_append, List.sum_append]

theorem negH_app (a b : List (ℝ × ℝ)) (t : ℝ) : negH (a ++ b) t = negH a t + negH b t := by
  simp [negH, List.map_append, List.sum_append]

theorem momH_app (a b : List (ℝ × ℝ)) (t : ℝ) : momH (a ++ b) t = momH a t + momH b t := by
  simp [momH, List.map_append, List.sum_append]

/-- The data of one vertex: weight, profile, error, bonus, capacity line values. -/
structure VD where
  (w A B err α : ℝ) (hs : List (ℝ × ℝ)) (kv : ℕ → ℝ) (js : List (ℝ × ℝ))

def mixH : List VD → List (ℝ × ℝ)
  | [] => []
  | v :: vs => scaleH v.w v.hs ++ mixH vs

/-- Weighted sum over the vertices. -/
def wsum (vs : List VD) (f : VD → ℝ) : ℝ := (vs.map fun v => v.w * f v).sum

theorem wsum_cons (v : VD) (vs : List VD) (f : VD → ℝ) :
    wsum (v :: vs) f = v.w * f v + wsum vs f := by
  simp [wsum]

theorem wsum_nil (f : VD → ℝ) : wsum [] f = 0 := by simp [wsum]

theorem wsum_add (vs : List VD) (f g : VD → ℝ) :
    wsum vs (fun v => f v + g v) = wsum vs f + wsum vs g := by
  induction vs with
  | nil => simp [wsum]
  | cons v vs ih => rw [wsum_cons, wsum_cons, wsum_cons, ih]; ring

theorem wsum_smul (vs : List VD) (c : ℝ) (f : VD → ℝ) :
    wsum vs (fun v => c * f v) = c * wsum vs f := by
  induction vs with
  | nil => simp [wsum]
  | cons v vs ih => rw [wsum_cons, wsum_cons, ih]; ring

theorem wsum_const (vs : List VD) (c : ℝ) : wsum vs (fun _ => c) = c * wsum vs (fun _ => 1) := by
  have := wsum_smul vs c (fun _ => 1)
  simpa using this

theorem wsum_le (vs : List VD) (hw : ∀ v ∈ vs, 0 ≤ v.w) (f g : VD → ℝ)
    (hfg : ∀ v ∈ vs, f v ≤ g v) : wsum vs f ≤ wsum vs g := by
  induction vs with
  | nil => simp [wsum]
  | cons v vs ih =>
    rw [wsum_cons, wsum_cons]
    have h1 := mul_le_mul_of_nonneg_left (hfg v (by simp)) (hw v (by simp))
    have h2 := ih (fun u hu => hw u (by simp [hu])) (fun u hu => hfg u (by simp [hu]))
    linarith

theorem wsum_nonneg (vs : List VD) (hw : ∀ v ∈ vs, 0 ≤ v.w) (f : VD → ℝ)
    (hf : ∀ v ∈ vs, 0 ≤ f v) : 0 ≤ wsum vs f := by
  have := wsum_le vs hw (fun _ => 0) f hf
  simpa [wsum] using this

theorem wsum_pos (vs : List VD) (hw : ∀ v ∈ vs, 0 ≤ v.w) (hw1 : wsum vs (fun _ => 1) = 1)
    (f : VD → ℝ) (hf : ∀ v ∈ vs, 0 < f v) : 0 < wsum vs f := by
  induction vs with
  | nil => simp [wsum] at hw1
  | cons v vs ih =>
    rw [wsum_cons] at hw1 ⊢
    have hv := hw v (by simp)
    have hrest : 0 ≤ wsum vs f :=
      wsum_nonneg vs (fun u hu => hw u (by simp [hu])) f (fun u hu => (hf u (by simp [hu])).le)
    rcases hv.eq_or_lt with h0 | h0
    · rw [← h0] at hw1 ⊢
      have : wsum vs (fun _ => 1) = 1 := by linarith
      have := ih (fun u hu => hw u (by simp [hu])) this (fun u hu => hf u (by simp [hu]))
      linarith
    · have := mul_pos h0 (hf v (by simp))
      linarith

theorem phiH_mix (vs : List VD) (t : ℝ) :
    phiH (wsum vs VD.A) (wsum vs VD.B) (mixH vs) t = wsum vs (fun v => phiH v.A v.B v.hs t) := by
  induction vs with
  | nil => simp [phiH, wsum, mixH, hingeVal]
  | cons v vs ih =>
    simp only [phiH] at ih ⊢
    rw [mixH, hingeVal_app, hingeVal_scale, wsum_cons, wsum_cons, wsum_cons, ← ih]; ring

theorem intH_mix (vs : List VD) (t : ℝ) :
    intH (wsum vs VD.A) (wsum vs VD.B) (mixH vs) t = wsum vs (fun v => intH v.A v.B v.hs t) := by
  induction vs with
  | nil => simp [intH, wsum, mixH]
  | cons v vs ih =>
    simp only [intH_cub] at ih ⊢
    rw [mixH, cubH_app, cubH_scale, wsum_cons, wsum_cons, wsum_cons, ← ih]; ring

theorem negH_mix (vs : List VD) (hw : ∀ v ∈ vs, 0 ≤ v.w) (t : ℝ) :
    negH (mixH vs) t = wsum vs (fun v => negH v.hs t) := by
  induction vs with
  | nil => simp [negH, wsum, mixH]
  | cons v vs ih =>
    rw [mixH, negH_app, negH_scale (hw v (by simp)), wsum_cons,
      ih (fun u hu => hw u (by simp [hu]))]

theorem momH_mix (vs : List VD) (hw : ∀ v ∈ vs, 0 ≤ v.w) (t : ℝ) :
    momH (mixH vs) t = wsum vs (fun v => momH v.hs t) := by
  induction vs with
  | nil => simp [momH, wsum, mixH]
  | cons v vs ih =>
    rw [mixH, momH_app, momH_scale (hw v (by simp)), wsum_cons,
      ih (fun u hu => hw u (by simp [hu]))]

theorem mixH_mem {vs : List VD} {p : ℝ × ℝ} (hp : p ∈ mixH vs) : ∃ v ∈ vs, ∃ q ∈ v.hs, p.2 = q.2 := by
  induction vs with
  | nil => simp [mixH] at hp
  | cons v vs ih =>
    rw [mixH, List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [scaleH, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨v, by simp, q, hq, rfl⟩
    · obtain ⟨u, hu, q, hq, e⟩ := ih hp
      exact ⟨u, by simp [hu], q, hq, e⟩

/-- The slack of `reserve_of_slack`. -/
def slackF (A B : ℝ) (hs : List (ℝ × ℝ)) (err α C u0 u1 x t : ℝ) : ℝ :=
  intH A B hs t + x * t * (A / 2 - err * t / 2) +
    x ^ 2 * ((A - phiH A B hs t) / 6 - err * t / 2) -
    x ^ 2 * (negH hs t * t - momH hs t) / 8 - x ^ 3 * negH hs t / 24 + α * x -
    C * x ^ 2 * (t + x) * (u0 + u1 * t)

theorem wsum_slack0 (vs : List VD) (x t K0 : ℝ) (a b c d e f g' : VD → ℝ) :
    wsum vs (fun u => a u + x * t * (b u / 2 - c u * t / 2) +
      x ^ 2 * ((b u - d u) / 6 - c u * t / 2) - x ^ 2 * (e u * t - f u) / 8 -
      x ^ 3 * e u / 24 + g' u * x - K0) =
    wsum vs a + x * t * (wsum vs b / 2 - wsum vs c * t / 2) +
      x ^ 2 * ((wsum vs b - wsum vs d) / 6 - wsum vs c * t / 2) -
      x ^ 2 * (wsum vs e * t - wsum vs f) / 8 - x ^ 3 * wsum vs e / 24 + wsum vs g' * x -
      K0 * wsum vs (fun _ => 1) := by
  induction vs with
  | nil => simp [wsum]
  | cons u us ih =>
    simp only [wsum_cons]
    rw [ih]; ring

theorem slackF_mix (vs : List VD) (hw : ∀ v ∈ vs, 0 ≤ v.w) (hw1 : wsum vs (fun _ => 1) = 1)
    (C u0 u1 x t : ℝ) :
    slackF (wsum vs VD.A) (wsum vs VD.B) (mixH vs) (wsum vs VD.err) (wsum vs VD.α) C u0 u1 x t =
      wsum vs (fun v => slackF v.A v.B v.hs v.err v.α C u0 u1 x t) := by
  have h := wsum_slack0 vs x t (C * x ^ 2 * (t + x) * (u0 + u1 * t))
    (fun u => intH u.A u.B u.hs t) VD.A VD.err (fun u => phiH u.A u.B u.hs t)
    (fun u => negH u.hs t) (fun u => momH u.hs t) VD.α
  unfold slackF
  rw [h, intH_mix, phiH_mix, negH_mix vs hw, momH_mix vs hw, hw1]
  ring

/-! ## The reserve from vertex data -/

theorem reserve_of_vertices (K : ℕ → ℝ) (vs : List VD) (hw : ∀ v ∈ vs, 0 ≤ v.w)
    (hw1 : wsum vs (fun _ => 1) = 1) (r : ℕ → ℝ) (n : ℕ) (s g Abank C u0 u1 : ℝ)
    (hs0 : 0 < s) (hg : 0 < g) (hg3 : 3 * g < 1) (hn : (n : ℝ) + 1 ≤ 2 * s)
    (hK1 : ∀ a < n, 1 ≤ K a) (hr : ∀ a < n, 0 < r a)
    (hkv : ∀ v ∈ vs, ∀ a < n, 0 < v.kv a)
    (hKk : ∀ a < n, K a ≤ s * wsum vs (fun v => v.kv a))
    (hb : ∀ v ∈ vs, ∀ p ∈ v.hs, 0 ≤ p.2)
    (htan : ∀ v ∈ vs, ∀ a < n, phiH v.A v.B v.hs ((a : ℝ) / s) ≤
      2 / r a - v.kv a / r a ^ 2 - g / (1 - g * ((a : ℝ) / s)))
    (herr0 : ∀ v ∈ vs, 0 ≤ v.err)
    (herr : ∀ v ∈ vs, ∀ a < n, -phiH v.A v.B v.hs ((a : ℝ) / s) * (g / (1 - 3 * g)) ≤ v.err)
    (hA0 : 0 ≤ Abank) (hA1 : Abank < 1) (hC : 1 / (1 - Abank) ≤ C)
    (hA : Abank ≤ (1 / s) ^ 2 * (u0 + u1 * ((n : ℝ) / s)))
    (hF : ∀ v ∈ vs, 0 ≤ slackF v.A v.B v.hs v.err v.α C u0 u1 (1 / s) ((n : ℝ) / s)) :
    ((1 - Abank) ^ (n + 1))⁻¹ * (uniformProduct K (n + 1) 0 * Real.exp (-wsum vs VD.α)) ≤
      degreeProfile (g / s) (n + 1) := by
  have hkpos : ∀ a < n, 0 < wsum vs (fun v => v.kv a) :=
    fun a ha => wsum_pos vs hw hw1 _ (fun v hv => hkv v hv a ha)
  refine reserve_of_slack K (fun a => wsum vs (fun v => v.kv a)) (wsum vs VD.A) (wsum vs VD.B)
    (mixH vs) ?_ n s g (wsum vs VD.err) (wsum vs VD.α) Abank C u0 u1 hs0 hg hg3 hn hK1
    hkpos hKk ?_ ?_ ?_ hA0 hA1 hC hA ?_
  · intro p hp
    obtain ⟨v, hv, q, hq, e⟩ := mixH_mem hp
    rw [e]; exact hb v hv q hq
  · intro a ha
    rw [phiH_mix]
    have h1 := wsum_le vs hw _ _ (fun v hv => htan v hv a ha)
    have e : wsum vs (fun v => 2 / r a - v.kv a / r a ^ 2 - g / (1 - g * ((a : ℝ) / s))) =
        2 / r a - wsum vs (fun v => v.kv a) / r a ^ 2 - g / (1 - g * ((a : ℝ) / s)) := by
      have e1 : (fun v : VD => 2 / r a - v.kv a / r a ^ 2 - g / (1 - g * ((a : ℝ) / s))) =
          fun v => (2 / r a - g / (1 - g * ((a : ℝ) / s))) + (-(1 / r a ^ 2)) * v.kv a := by
        funext v; ring
      rw [e1, wsum_add, wsum_const, wsum_smul, hw1]; ring
    have ht := tangent_le_recip (hr a ha) (hkpos a ha)
    linarith
  · exact wsum_nonneg vs hw _ herr0
  · intro a ha
    rw [phiH_mix]
    have h1 := wsum_le vs hw _ _ (fun v hv => herr v hv a ha)
    have e : -wsum vs (fun v => phiH v.A v.B v.hs ((a : ℝ) / s)) * (g / (1 - 3 * g)) =
        wsum vs (fun v => -phiH v.A v.B v.hs ((a : ℝ) / s) * (g / (1 - 3 * g))) := by
      have e1 : (fun v : VD => -phiH v.A v.B v.hs ((a : ℝ) / s) * (g / (1 - 3 * g))) =
          fun v => (-(g / (1 - 3 * g))) * phiH v.A v.B v.hs ((a : ℝ) / s) := by
        funext v; ring
      rw [e1, wsum_smul]; ring
    rw [e]; exact h1
  · have := slackF_mix vs hw hw1 C u0 u1 (1 / s) ((n : ℝ) / s)
    have h2 := wsum_nonneg vs hw _ hF
    rw [← this] at h2
    simpa only [slackF] using h2

/-! ## Certificates at the vertices -/

/-- The same cells up to the intercepts. -/
def shapeEq : List Cell → List Cell → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a.l = b.l ∧ a.h = b.h ∧ a.r = b.r ∧ a.β = b.β) && shapeEq as bs
  | _, _ => false

theorem shapeEq_facts : ∀ {as bs : List Cell}, shapeEq as bs = true →
    as.length = bs.length ∧ ∀ i < as.length,
      as[i]!.l = bs[i]!.l ∧ as[i]!.h = bs[i]!.h ∧ as[i]!.r = bs[i]!.r ∧ as[i]!.β = bs[i]!.β
  | [], [], _ => ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | a :: as, b :: bs, h => by
    simp only [shapeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨e1, e2, e3, e4⟩, h⟩ := h
    obtain ⟨hl, hi⟩ := shapeEq_facts h
    refine ⟨by simp [hl], fun i hi' => ?_⟩
    cases i with
    | zero => simp [e1, e2, e3, e4]
    | succ i =>
      have : i < as.length := by simpa using hi'
      simpa using hi i this
  | [], _ :: _, h => by simp [shapeEq] at h
  | _ :: _, [], h => by simp [shapeEq] at h

theorem getBang_mem {l : List Cell} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h

/-- The walk gives a piece with `t < h`, unless it is the last one (`h = 2`). -/
theorem walkFrom_sound2 (f : ℕ) (pr : Prof) : ∀ (ps : List Piece) (s : ℚ),
    walkFrom f pr s ps = true → ∀ t : ℝ, (s : ℝ) ≤ t → t ≤ 2 →
      ∃ pc ∈ ps, pieceOK f pr pc = true ∧ (pc.l : ℝ) ≤ t ∧ t ≤ pc.h ∧
        (t < pc.h ∨ pc.h = 2) ∧
        (∀ p ∈ pr.P pc, (p.2 : ℝ) ≤ t) ∧ (∀ p ∈ pr.Q pc, t < (p.2 : ℝ))
  | [], s, h => by simp [walkFrom] at h
  | [pc], s, h => by
    intro t hst ht2
    simp only [walkFrom, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hl, hh⟩, hQ⟩, hok⟩ := h
    obtain ⟨_, _, _, hP, _⟩ := pieceOK_facts hok
    refine ⟨pc, by simp, hok, by rw [hl]; exact hst, by rw [hh]; exact_mod_cast ht2,
      Or.inr hh, fun p hp => ?_, by rw [hQ]; simp⟩
    have := hP p hp
    have : (p.2 : ℝ) ≤ pc.l := by exact_mod_cast this
    rw [hl] at this; linarith
  | pc :: pc' :: rest, s, h => by
    intro t hst ht2
    simp only [walkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hok⟩, hrest⟩ := h
    obtain ⟨_, _, _, hP, hQ⟩ := pieceOK_facts hok
    rcases lt_or_ge t (pc.h : ℝ) with hth | hth
    · refine ⟨pc, by simp, hok, by rw [hl]; exact hst, hth.le, Or.inl hth, fun p hp => ?_,
        fun p hp => ?_⟩
      · have : (p.2 : ℝ) ≤ pc.l := by exact_mod_cast hP p hp
        rw [hl] at this; linarith
      · have : (pc.h : ℝ) ≤ p.2 := by exact_mod_cast hQ p hp
        linarith
    · obtain ⟨q, hq, rest'⟩ := walkFrom_sound2 f pr (pc' :: rest) pc.h hrest t hth ht2
      exact ⟨q, List.mem_cons_of_mem _ hq, rest'⟩

/-- What one certificate gives at a size `s` and a time `n/s`. -/
theorem cert_facts (c : Cert) (hc : certOK c = true) (s : ℝ) (hs : (c.S0 : ℝ) ≤ s) (n : ℕ)
    (hn1 : 1 ≤ n) (hn : (n : ℝ) + 1 ≤ 2 * s) (α : ℝ)
    (hbonus : ∀ pc ∈ c.pieces, (pc.l : ℝ) ≤ n / s → (n : ℝ) / s ≤ pc.h →
      ((n : ℝ) / s < pc.h ∨ pc.h = 2) →
      ((pc.A0 : ℝ) * (n / s) - pc.A1) + (1 / s) * (pc.B1 - pc.B0 * (n / s)) ≤ α * (1 / s)) :
    (∀ p ∈ realH c.hs, 0 ≤ p.2) ∧ (0 : ℝ) ≤ c.err ∧ (0 : ℝ) < c.g ∧ 3 * (c.g : ℝ) < 1 ∧
    (1 : ℝ) ≤ c.S0 ∧ (0 : ℝ) ≤ c.u0 ∧ (0 : ℝ) ≤ c.u1 ∧
    ((c.u0 : ℝ) + 2 * c.u1) / (c.S0 : ℝ) ^ 2 < 1 ∧
    1 / (1 - ((c.u0 : ℝ) + 2 * c.u1) / (c.S0 : ℝ) ^ 2) ≤ c.C ∧
    (∀ d ∈ c.cells, cellGood c.g c.S0 c.A c.B c.err c.hs d = true) ∧
    cellsFrom (cellGood c.g c.S0 c.A c.B c.err c.hs) 0 c.cells = true ∧
    0 ≤ slackF c.A c.B (realH c.hs) c.err α c.C c.u0 c.u1 (1 / s) ((n : ℝ) / s) := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hc
  obtain ⟨hg, hg3, hS0, herr, hlo, hu0, hu1, hden, hCC, hcells, hwalk⟩ := hc
  have hS0' : (1 : ℝ) ≤ c.S0 := by exact_mod_cast hS0
  have hs0 : 0 < s := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set t : ℝ := (n : ℝ) / s with htdef
  set x : ℝ := 1 / s with hxdef
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 2 := by rw [htdef, div_le_iff₀ hs0]; linarith
  have hxt : x ≤ t := by rw [hxdef, htdef]; exact div_le_div_of_nonneg_right hnR hs0.le
  have hxu : x ≤ ((1 / c.S0 : ℚ) : ℝ) := by
    push_cast; rw [hxdef]; exact one_div_le_one_div_of_le (by linarith) hs
  obtain ⟨pc, hpc, hok, hlt, hth, hlast, hP, hQ⟩ :=
    walkFrom_sound2 c.fuel c.prof c.pieces 0 hwalk t (by simpa using ht0) ht2
  have hGx := pieceOK_sound hok t hlt hth x (by positivity) hxt hxu
  have hb := hbonus pc hpc hlt hth hlast
  have hF := hF_of_slack (A := c.A) (B := c.B) (P := c.prof.P pc) (Q := c.prof.Q pc)
    (err := c.err) (A0 := pc.A0) (A1 := pc.A1) (B0 := pc.B0) (B1 := pc.B1) (C := c.C)
    (u0 := c.u0) (u1 := c.u1) (α := α) (x := x) (t := t) hP hQ (by linarith) hGx
  rw [prof_take_drop] at hF
  refine ⟨?_, by exact_mod_cast herr, by exact_mod_cast hg, by exact_mod_cast hg3, hS0',
    by exact_mod_cast hu0, by exact_mod_cast hu1, by exact_mod_cast hden,
    by exact_mod_cast hCC, cellsFrom_all _ c.cells 0 hcells, hcells, ?_⟩
  · intro p hp
    simp only [realH, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    show (0 : ℝ) ≤ (q.2 : ℝ)
    exact_mod_cast hlo q hq
  · unfold slackF; exact hF

/-- A weighted vertex: weight, certificate, bonus. -/
abbrev WV := ℝ × Cert × ℝ

/-- **Soundness of vertex certificates.** -/
theorem cert_sound_vertices (cs : List WV) (cells0 : List Cell) (g S0 C u0 u1 : ℚ)
    (hok : ∀ p ∈ cs, certOK p.2.1 = true ∧ 0 ≤ p.1 ∧ p.2.1.g = g ∧ p.2.1.S0 = S0 ∧
      p.2.1.C = C ∧ p.2.1.u0 = u0 ∧ p.2.1.u1 = u1 ∧ shapeEq p.2.1.cells cells0 = true)
    (hw1 : (cs.map fun p => p.1).sum = 1)
    (s : ℝ) (hs : (S0 : ℝ) ≤ s) (n : ℕ) (hn1 : 1 ≤ n) (hn : (n : ℝ) + 1 ≤ 2 * s) (K : ℕ → ℝ)
    (hK : ∀ a < n, 1 ≤ K a ∧ ∃ i < cells0.length, ((cells0[i]!).l : ℝ) ≤ a / s ∧
      (a : ℝ) / s ≤ (cells0[i]!).h ∧
      K a ≤ s * (cs.map fun p => p.1 * (((p.2.1.cells[i]!).α : ℝ) +
        (cells0[i]!).β * ((a : ℝ) / s))).sum)
    (hbonus : ∀ p ∈ cs, ∀ pc ∈ p.2.1.pieces, (pc.l : ℝ) ≤ n / s → (n : ℝ) / s ≤ pc.h →
      ((n : ℝ) / s < pc.h ∨ pc.h = 2) →
      ((pc.A0 : ℝ) * (n / s) - pc.A1) + (1 / s) * (pc.B1 - pc.B0 * (n / s)) ≤ p.2.2 * (1 / s))
    (Abank : ℝ) (hA0 : 0 ≤ Abank) (hA : Abank ≤ (1 / s) ^ 2 * (u0 + u1 * ((n : ℝ) / s))) :
    ((1 - Abank) ^ (n + 1))⁻¹ *
        (uniformProduct K (n + 1) 0 * Real.exp (-(cs.map fun p => p.1 * p.2.2).sum)) ≤
      degreeProfile (g / s) (n + 1) := by
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∈ cs := by
    rcases cs with _ | ⟨p, _⟩
    · simp at hw1
    · exact ⟨p, by simp⟩
  have hfacts := fun p (hp : p ∈ cs) => cert_facts p.2.1 (hok p hp).1 s
    (by rw [(hok p hp).2.2.2.1]; exact hs) n hn1 hn p.2.2 (hbonus p hp)
  obtain ⟨-, -, hg0, hg30, hS01, hu00, hu10, hden0, hCC0, -⟩ := hfacts p0 hp0
  obtain ⟨-, -, eg0, eS0, eC0, eu00, eu10, -⟩ := hok p0 hp0
  rw [eg0] at hg0 hg30; rw [eS0, eu00, eu10] at hden0; rw [eS0, eu00, eu10, eC0] at hCC0
  rw [eS0] at hS01; rw [eu00] at hu00; rw [eu10] at hu10
  have hs0 : 0 < s := by linarith
  choose! idx hidx hil hih hiK using fun a (ha : a < n) => (hK a ha).2
  let toV : WV → VD := fun p => ⟨p.1, p.2.1.A, p.2.1.B, p.2.1.err, p.2.2, realH p.2.1.hs,
    fun a => ((p.2.1.cells[idx a]!).α : ℝ) + (cells0[idx a]!).β * ((a : ℝ) / s), []⟩
  set vs := cs.map toV with hvs
  have hwsum : ∀ f : VD → ℝ, wsum vs f = (cs.map fun p => p.1 * f (toV p)).sum := by
    intro f; simp only [wsum, hvs, List.map_map]; rfl
  have hmem : ∀ v ∈ vs, ∃ p ∈ cs, v = toV p := by
    intro v hv; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact ⟨p, hp, rfl⟩
  -- the cell of a vertex
  have hcell : ∀ p ∈ cs, ∀ a < n, cellGood g S0 p.2.1.A p.2.1.B p.2.1.err p.2.1.hs
      (p.2.1.cells[idx a]!) = true ∧ ((p.2.1.cells[idx a]!).l : ℝ) ≤ a / s ∧
      (a : ℝ) / s ≤ (p.2.1.cells[idx a]!).h ∧ (p.2.1.cells[idx a]!).r = (cells0[idx a]!).r ∧
      (p.2.1.cells[idx a]!).β = (cells0[idx a]!).β := by
    intro p hp a ha
    obtain ⟨-, -, eg, eS, -, -, -, hsh⟩ := hok p hp
    obtain ⟨hlen, hget⟩ := shapeEq_facts hsh
    have hi : idx a < p.2.1.cells.length := by rw [hlen]; exact hidx a ha
    obtain ⟨e1, e2, e3, e4⟩ := hget _ hi
    obtain ⟨-, -, -, -, -, -, -, -, -, hall, -⟩ := hfacts p hp
    have hgood := hall _ (getBang_mem hi)
    rw [eg, eS] at hgood
    refine ⟨hgood, ?_, ?_, e3, e4⟩
    · rw [e1]; exact hil a ha
    · rw [e2]; exact hih a ha
  have hz2 : ∀ a < n, (a : ℝ) / s ≤ 2 - 2 / s := by
    intro a ha
    have : (a : ℝ) + 2 ≤ 2 * s := by
      have : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
      linarith
    rw [div_le_iff₀ hs0, sub_mul, div_mul_cancel₀ _ hs0.ne']; linarith
  have hS0s : ((S0 : ℚ) : ℝ) ≤ s := hs
  obtain ⟨hA1, hAC⟩ := bankLoss_C S0 s Abank u0 u1 ((n : ℝ) / s) (by linarith) hS0s hu00 hu10
    (by positivity) (by rw [div_le_iff₀ hs0]; linarith) hA0 hA hden0
  have hw1' : wsum vs (fun _ => 1) = 1 := by rw [hwsum]; simpa using hw1
  have hα : wsum vs VD.α = (cs.map fun p => p.1 * p.2.2).sum := by rw [hwsum]
  rw [← hα]
  refine reserve_of_vertices K vs ?_ hw1' (fun a => ((cells0[idx a]!).r : ℝ)) n s g Abank C u0 u1
    hs0 hg0 hg30 hn (fun a ha => (hK a ha).1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA0 hA1 (hAC.trans hCC0) hA ?_
  · intro v hv; obtain ⟨p, hp, rfl⟩ := hmem v hv; exact (hok p hp).2.1
  · intro a ha
    obtain ⟨hgood, hl, hh, er, -⟩ := hcell p0 hp0 a ha
    have := (cellGood_tangent hgood _ hl hh).2
    rw [er] at this; exact this
  · intro v hv a ha
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    obtain ⟨hgood, hl, hh, -, eβ⟩ := hcell p hp a ha
    have h1 := (cellGood_sound hgood _ hl hh).2.1 s hs hS01 (hz2 a ha)
    show 0 < ((p.2.1.cells[idx a]!).α : ℝ) + (cells0[idx a]!).β * ((a : ℝ) / s)
    rw [← eβ]
    exact pos_of_mul_pos_right (by linarith) hs0.le
  · intro a ha
    rw [hwsum]; exact hiK a ha
  · intro v hv q hq
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    exact (hfacts p hp).1 q hq
  · intro v hv a ha
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    obtain ⟨hgood, hl, hh, er, eβ⟩ := hcell p hp a ha
    have := (cellGood_tangent hgood _ hl hh).1
    unfold tangentT at this
    rw [er, eβ] at this
    show phiH p.2.1.A p.2.1.B (realH p.2.1.hs) ((a : ℝ) / s) ≤
      2 / (cells0[idx a]!).r - (((p.2.1.cells[idx a]!).α : ℝ) + (cells0[idx a]!).β * ((a : ℝ) / s)) /
        ((cells0[idx a]!).r : ℝ) ^ 2 - g / (1 - g * ((a : ℝ) / s))
    exact this
  · intro v hv; obtain ⟨p, hp, rfl⟩ := hmem v hv; exact (hfacts p hp).2.1
  · intro v hv a ha
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    obtain ⟨hgood, hl, hh, -, -⟩ := hcell p hp a ha
    exact (cellGood_sound hgood _ hl hh).2.2
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    obtain ⟨-, -, -, -, eC, eu0, eu1, -⟩ := hok p hp
    have := (hfacts p hp).2.2.2.2.2.2.2.2.2.2.2
    rw [eC, eu0, eu1] at this
    exact this

end PoissonReserve.Paper1
