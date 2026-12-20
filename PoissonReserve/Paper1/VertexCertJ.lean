module

public import PoissonReserve.Paper1.ReaderJump
public import PoissonReserve.Paper1.VertexCert

/-!
# Vertex certificates with jumps (seamed integral, 09175)

A certificate with jumps `CertJ` adds to a profile certificate a list of jumps `(u, J)`: its
profile is `φ = φ_c + Σ J 1[u ≤ ·]`.

* Cells: no jump lies inside a cell, and on `[l, h)` the profile is `φ_c` shifted by the jumps up
  to `l`; `cellGoodJ` is `cellGood` with `A` so shifted (`cellGoodJ_tangent`, `cellGoodJ_sound`).
* Pieces: no jump inside a piece; the three polynomials carry `Σ J (t - u)²/2` over the passed
  jumps, the tails also `- x Σ |J| (t - u)/2`, and `B0 + err + Σ|J|/2 ≤ A/2` (`pieceOKJ_sound`).
* `cert_sound_verticesJ`: `cert_sound_vertices` for such certificates, for depths in half-open
  cells.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1

/-! ## Rational jumps -/

def realJ (js : List (ℚ × ℚ)) : List (ℝ × ℝ) := js.map fun p => ((p.1 : ℝ), (p.2 : ℝ))

/-- The jumps up to `z`. -/
def shiftQ (js : List (ℚ × ℚ)) (z : ℚ) : ℚ := (js.map fun p => if p.1 ≤ z then p.2 else 0).sum

/-- No jump strictly inside `(l, h)`. -/
def noJumpIn (js : List (ℚ × ℚ)) (l h : ℚ) : Bool := js.all fun p => decide (p.1 ≤ l ∨ h ≤ p.1)

theorem noJumpIn_facts {js : List (ℚ × ℚ)} {l h : ℚ} (hn : noJumpIn js l h = true) :
    ∀ p ∈ js, p.1 ≤ l ∨ h ≤ p.1 := by
  simpa [noJumpIn] using hn

/-- `z` is in `[l, h)`, or at `h` where no jump sits. -/
def InCell (js : List (ℚ × ℚ)) (h : ℚ) (z : ℝ) : Prop := z < h ∨ (z = h ∧ ∀ p ∈ js, p.1 ≠ h)

theorem InCell.le {js : List (ℚ × ℚ)} {h : ℚ} {z : ℝ} (hz : InCell js h z) : z ≤ h := by
  rcases hz with hz | ⟨hz, -⟩
  · exact hz.le
  · exact hz.le

theorem InCell.tail {p : ℚ × ℚ} {js : List (ℚ × ℚ)} {h : ℚ} {z : ℝ} (hz : InCell (p :: js) h z) :
    InCell js h z := by
  rcases hz with hz | ⟨hz, hj⟩
  · exact Or.inl hz
  · exact Or.inr ⟨hz, fun q hq => hj q (by simp [hq])⟩

theorem InCell.of_lt {js : List (ℚ × ℚ)} {h : ℚ} {z : ℝ} (hz : z < h) : InCell js h z := Or.inl hz

theorem stepH_const (js : List (ℚ × ℚ)) {l h : ℚ} (hn : noJumpIn js l h = true) (z : ℝ)
    (hl : (l : ℝ) ≤ z) (hz : InCell js h z) : stepH (realJ js) z = shiftQ js l := by
  have hf := noJumpIn_facts hn
  induction js with
  | nil => simp [stepH, realJ, shiftQ]
  | cons p js ih =>
    have hrest : noJumpIn js l h = true := by
      simp only [noJumpIn, List.all_cons, Bool.and_eq_true] at hn; exact hn.2
    have e := ih hrest hz.tail (fun q hq => hf q (by simp [hq]))
    simp only [stepH, realJ, shiftQ, List.map_cons, List.sum_cons] at e ⊢
    rw [e]
    push_cast
    congr 1
    rcases hf p (by simp) with h1 | h1
    · have h1' : (p.1 : ℝ) ≤ l := by exact_mod_cast h1
      rw [if_pos (h1'.trans hl), if_pos h1]; push_cast; ring
    · have h1' : (h : ℝ) ≤ p.1 := by exact_mod_cast h1
      have : ¬ ((p.1 : ℝ) ≤ z) := by
        intro hc
        rcases hz with hz | ⟨hz, hj⟩
        · linarith
        · have hne := hj p (by simp)
          have : (p.1 : ℝ) = h := le_antisymm (hc.trans hz.le) h1'
          exact hne (by exact_mod_cast this)
      have hl' : ¬ (p.1 ≤ l) := by
        intro hc
        have : (p.1 : ℝ) ≤ l := by exact_mod_cast hc
        linarith
      rw [if_neg this, if_neg hl']; push_cast; ring

theorem phiH_shift (A S B : ℝ) (hs : List (ℝ × ℝ)) (z : ℝ) :
    phiH (A + S) B hs z = phiH A B hs z + S := by
  unfold phiH; ring

/-! ## Cells -/

def cellGoodJ (g S0 A B err : ℚ) (hs js : List (ℚ × ℚ)) (c : Cell) : Bool :=
  cellGood g S0 (A + shiftQ js c.l) B err hs c && noJumpIn js c.l c.h

theorem cellGoodJ_val {g S0 A B err : ℚ} {hs js : List (ℚ × ℚ)} {c : Cell}
    (hc : cellGoodJ g S0 A B err hs js c = true) (z : ℝ) (hz0 : (c.l : ℝ) ≤ z) (hz1 : InCell js c.h z) :
    phiH A B (realH hs) z + stepH (realJ js) z =
      phiH ((A + shiftQ js c.l : ℚ) : ℝ) B (realH hs) z := by
  simp only [cellGoodJ, Bool.and_eq_true] at hc
  rw [stepH_const js hc.2 z hz0 hz1]
  push_cast
  rw [phiH_shift]

theorem cellGoodJ_tangent {g S0 A B err : ℚ} {hs js : List (ℚ × ℚ)} {c : Cell}
    (hc : cellGoodJ g S0 A B err hs js c = true) (z : ℝ) (hz0 : (c.l : ℝ) ≤ z) (hz1 : InCell js c.h z) :
    phiH A B (realH hs) z + stepH (realJ js) z ≤ tangentT g c.r c.α c.β z ∧ (0 : ℝ) < c.r := by
  rw [cellGoodJ_val hc z hz0 hz1]
  simp only [cellGoodJ, Bool.and_eq_true] at hc
  exact cellGood_tangent hc.1 z hz0 hz1.le

theorem cellGoodJ_sound {g S0 A B err : ℚ} {hs js : List (ℚ × ℚ)} {c : Cell}
    (hc : cellGoodJ g S0 A B err hs js c = true) (z : ℝ) (hz0 : (c.l : ℝ) ≤ z) (hz1 : InCell js c.h z) :
    (∀ s : ℝ, (S0 : ℝ) ≤ s → 1 ≤ (S0 : ℝ) → z ≤ 2 - 2 / s → 1 < s * (c.α + c.β * z)) ∧
    -(phiH A B (realH hs) z + stepH (realJ js) z) * (g / (1 - 3 * g)) ≤ err := by
  rw [cellGoodJ_val hc z hz0 hz1]
  simp only [cellGoodJ, Bool.and_eq_true] at hc
  have := cellGood_sound hc.1 z hz0 hz1.le
  exact ⟨this.2.1, this.2.2⟩

/-! ## Polynomials of the jumps -/

/-- `J (t - u)² / 2`. -/
def jq1 (p : ℚ × ℚ) : List ℚ := [p.2 * p.1 ^ 2 / 2, -(p.2 * p.1), p.2 / 2]

/-- `|J| (t - u) / 2`. -/
def jd1 (p : ℚ × ℚ) : List ℚ := [-(|p.2| * p.1) / 2, |p.2| / 2]

def jQ (js : List (ℚ × ℚ)) : List ℚ := sumP (js.map jq1)
def jD (js : List (ℚ × ℚ)) : List ℚ := sumP (js.map jd1)

/-- The jumps passed at `l`. -/
def passedJ (js : List (ℚ × ℚ)) (l : ℚ) : List (ℚ × ℚ) := js.filter fun p => decide (p.1 ≤ l)

/-- `- t D(t)`. -/
def negX (D : List ℚ) : List ℚ := 0 :: scaleP (-1) D

theorem evalP_negX (D : List ℚ) (t : ℝ) : evalP (negX D) t = -(t * evalP D t) := by
  simp only [negX, evalP, evalP_scaleP]; push_cast; ring

theorem jumps_eval (js : List (ℚ × ℚ)) {l h : ℚ} (hn : noJumpIn js l h = true) (t : ℝ)
    (hl : (l : ℝ) ≤ t) (ht : t ≤ h) :
    evalP (jQ (passedJ js l)) t = jumpQ (realJ js) t ∧
      evalP (jD (passedJ js l)) t = jumpC (realJ js) t := by
  have hf := noJumpIn_facts hn
  induction js with
  | nil => simp [jQ, jD, passedJ, jumpQ, jumpC, realJ, sumP, evalP]
  | cons p js ih =>
    have hrest : noJumpIn js l h = true := by
      simp only [noJumpIn, List.all_cons, Bool.and_eq_true] at hn; exact hn.2
    obtain ⟨e1, e2⟩ := ih hrest (fun q hq => hf q (by simp [hq]))
    simp only [jQ, jD, passedJ, realJ, jumpQ, jumpC] at e1 e2 ⊢
    simp only [List.map_cons, List.sum_cons]
    by_cases hp : p.1 ≤ l
    · have hp' : (p.1 : ℝ) ≤ t := (by exact_mod_cast hp : (p.1 : ℝ) ≤ l).trans hl
      rw [List.filter_cons_of_pos (by simpa using hp)]
      simp only [List.map_cons, sumP, evalP_addP]
      rw [e1, e2, max_eq_right (by linarith)]
      constructor
      · simp only [jq1, evalP]; push_cast; ring
      · simp only [jd1, evalP]; push_cast; ring
    · rw [List.filter_cons_of_neg (by simpa using hp)]
      have hhp : h ≤ p.1 := (hf p (by simp)).resolve_left hp
      have : t - p.1 ≤ 0 := by
        have : (h : ℝ) ≤ p.1 := by exact_mod_cast hhp
        linarith
      rw [e1, e2, max_eq_left this]
      constructor <;> simp

theorem jumpC_le_debit (js : List (ℚ × ℚ)) (hu : ∀ p ∈ js, 0 ≤ p.1) (t : ℝ) (ht : 0 ≤ t) :
    jumpC (realJ js) t ≤ t * (((js.map fun p => |p.2|).sum / 2 : ℚ) : ℝ) := by
  induction js with
  | nil => simp [jumpC, realJ]
  | cons p js ih =>
    have h1 := ih (fun q hq => hu q (by simp [hq]))
    simp only [jumpC, realJ, List.map_cons, List.sum_cons] at h1 ⊢
    push_cast at h1 ⊢
    have hp : (0 : ℝ) ≤ p.1 := by exact_mod_cast hu p (by simp)
    have hm : max 0 (t - (p.1 : ℝ)) ≤ t := max_le ht (by linarith)
    have ha : (0 : ℝ) ≤ |(p.2 : ℝ)| := abs_nonneg _
    have := mul_le_mul_of_nonneg_left hm ha
    nlinarith

/-! ## Pieces -/

def pieceOKJ (f : ℕ) (pr : Prof) (js : List (ℚ × ℚ)) (pc : Piece) : Bool :=
  decide (pc.l < pc.h) && decide (0 ≤ pc.l) && decide (pc.h ≤ 2) &&
  (pr.P pc).all (fun p => decide (p.2 ≤ pc.l)) && (pr.Q pc).all (fun p => decide (pc.h ≤ p.2)) &&
  noJumpIn js pc.l pc.h && js.all (fun p => decide (0 ≤ p.1)) &&
  decide (0 ≤ pc.B1) && decide (pc.B0 + pr.err + (js.map fun p => |p.2|).sum / 2 ≤ pr.A / 2) &&
  decide (0 ≤ pr.err) &&
  decide (0 ≤ pr.C) && decide (0 ≤ pr.u0) && decide (0 ≤ pr.u1) && decide (0 < pr.u) &&
  certRec f (integralP (addP (pr.I pc) (jQ (passedJ js pc.l))) pc.A0 pc.A1) pc.l pc.h &&
  (if pc.l < pr.u then
    certRec f (tailTP (addP (addP (pr.I pc) (jQ (passedJ js pc.l))) (negX (jD (passedJ js pc.l))))
      pr.A (interOf pr.A (pr.P pc)) (slopeOf pr.B (pr.P pc)) pr.err
      (negOf (pr.P pc)) (momOf (pr.P pc)) pc.A0 pc.A1 pc.B0 pc.B1 pr.C pr.u0 pr.u1)
      pc.l (min pc.h pr.u) else true) &&
  (if pr.u < pc.h then
    certRec f (tailUP (addP (addP (pr.I pc) (jQ (passedJ js pc.l)))
        (scaleP (-pr.u) (jD (passedJ js pc.l))))
      pr.A (interOf pr.A (pr.P pc)) (slopeOf pr.B (pr.P pc)) pr.err
      (negOf (pr.P pc)) (momOf (pr.P pc)) pc.A0 pc.A1 pc.B0 pc.B1 pr.C pr.u0 pr.u1 pr.u)
      (max pc.l pr.u) pc.h else true)

theorem pieceOKJ_facts {f : ℕ} {pr : Prof} {js : List (ℚ × ℚ)} {pc : Piece}
    (hc : pieceOKJ f pr js pc = true) :
    pc.l < pc.h ∧ 0 ≤ pc.l ∧ pc.h ≤ 2 ∧ (∀ p ∈ pr.P pc, p.2 ≤ pc.l) ∧
      (∀ p ∈ pr.Q pc, pc.h ≤ p.2) := by
  simp only [pieceOKJ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hc
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hc
  exact ⟨c1, c2, c3, c4, c5⟩

/-- The slack with jumps, from its two endpoints in `x`. -/
theorem slack_all_xJ {I0 A a b err neg mom A0 A1 B0 B1 C u0 u1 m x t Q D dJ : ℝ}
    (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hB1 : 0 ≤ B1) (hAe : B0 + err + dJ ≤ A / 2) (herr : 0 ≤ err)
    (hD : D ≤ t * dJ)
    (hneg : 0 ≤ neg) (hC : 0 ≤ C) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1)
    (hI : 0 ≤ I0 + Q + A0 * t - A1)
    (hm : 0 ≤ slackG (I0 + Q - m * D) A a b err neg mom A0 A1 B0 B1 C u0 u1 m t)
    (hx0 : 0 ≤ x) (hxm : x ≤ m) :
    0 ≤ slackG (I0 + Q - x * D) A a b err neg mom A0 A1 B0 B1 C u0 u1 x t := by
  set L := B1 - B0 * t + t * (A / 2 - err * t / 2) - D with hL
  set Dd := (A - (a + b * t)) / 6 - err * t / 2 - (neg * t - mom) / 8 - C * t * (u0 + u1 * t)
    with hDd
  set V := neg / 24 + C * (u0 + u1 * t) with hV
  have hform : ∀ y, slackG (I0 + Q - y * D) A a b err neg mom A0 A1 B0 B1 C u0 u1 y t =
      (I0 + Q + A0 * t - A1) + L * y + Dd * y ^ 2 - V * y ^ 3 := by
    intro y; simp only [slackG, hL, hDd, hV]; ring
  have hL0 : 0 ≤ L := by
    have h1 : A / 2 - err * t / 2 - B0 - dJ ≥ 0 := by nlinarith
    rw [hL]; nlinarith
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  rw [hform] at hm ⊢
  exact cubic_nonneg_of_endpoints _ L Dd V m x hL0 hV0 hx0 hxm hI hm

theorem pieceOKJ_sound {f : ℕ} {pr : Prof} {js : List (ℚ × ℚ)} {pc : Piece}
    (hc : pieceOKJ f pr js pc = true)
    (t : ℝ) (hlt : (pc.l : ℝ) ≤ t) (hth : t ≤ pc.h) (x : ℝ) (hx0 : 0 ≤ x) (hxt : x ≤ t)
    (hxu : x ≤ pr.u) :
    0 ≤ pieceG pr pc x t + jumpQ (realJ js) t - x * jumpC (realJ js) t := by
  simp only [pieceOKJ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hc
  obtain ⟨hlh, hl0, hh2, -, -, hnj, hju, hB1, hAe, herr, hC, hu0, hu1, hu, hint, htT, htU⟩ := hc
  have hnj' : noJumpIn js pc.l pc.h = true := hnj
  have ht0 : 0 ≤ t := le_trans (by exact_mod_cast hl0) hlt
  have ht2 : t ≤ 2 := hth.trans (by exact_mod_cast hh2)
  obtain ⟨eQ, eD⟩ := jumps_eval js hnj' t hlt hth
  set Iq := addP (pr.I pc) (jQ (passedJ js pc.l)) with hIq
  have hIe : evalP Iq t = evalP (pr.I pc) t + jumpQ (realJ js) t := by
    rw [hIq, evalP_addP, eQ]
  have hI := certRec_sound f hint hlh.le t hlt hth
  rw [integralP_eval, hIe] at hI
  have hm : ∃ m : ℝ, x ≤ m ∧ 0 ≤ slackG (evalP (pr.I pc) t + jumpQ (realJ js) t -
      m * jumpC (realJ js) t) pr.A (interOf pr.A (pr.P pc)) (slopeOf pr.B (pr.P pc)) pr.err
      (negOf (pr.P pc)) (momOf (pr.P pc)) pc.A0 pc.A1 pc.B0 pc.B1 pr.C pr.u0 pr.u1 m t := by
    have hT : ∀ hmin : t ≤ min (pc.h : ℝ) pr.u, pc.l < pr.u →
        0 ≤ slackG (evalP (pr.I pc) t + jumpQ (realJ js) t - t * jumpC (realJ js) t) pr.A
          (interOf pr.A (pr.P pc)) (slopeOf pr.B (pr.P pc)) pr.err (negOf (pr.P pc))
          (momOf (pr.P pc)) pc.A0 pc.A1 pc.B0 pc.B1 pr.C pr.u0 pr.u1 t t := by
      intro hmin hlu
      rw [if_pos hlu] at htT
      have hmin' : ((min pc.h pr.u : ℚ) : ℝ) = min (pc.h : ℝ) pr.u := by push_cast; rfl
      have := certRec_sound f htT (le_min hlh.le hlu.le) t hlt (by rw [hmin']; exact hmin)
      rw [tailTP_eval, evalP_addP, hIe, evalP_negX, eD] at this
      simpa [sub_eq_add_neg] using this
    rcases lt_or_ge t (pr.u : ℝ) with htu | htu
    · have hlu : pc.l < pr.u := by exact_mod_cast (lt_of_le_of_lt hlt htu)
      exact ⟨t, hxt, hT (le_min hth htu.le) hlu⟩
    · have huh : pr.u < pc.h ∨ (pr.u : ℝ) = pc.h := by
        rcases lt_or_eq_of_le (htu.trans hth) with h | h
        · left; exact_mod_cast h
        · right; exact h
      rcases huh with huh | huh
      · rw [if_pos huh] at htU
        have hmax : ((max pc.l pr.u : ℚ) : ℝ) = max (pc.l : ℝ) pr.u := by push_cast; rfl
        have := certRec_sound f htU (max_le hlh.le huh.le) t
          (by rw [hmax]; exact max_le hlt htu) hth
        rw [tailUP_eval, evalP_addP, hIe, evalP_scaleP, eD] at this
        refine ⟨pr.u, hxu, ?_⟩
        push_cast at this
        simpa [sub_eq_add_neg, neg_mul] using this
      · have ht : t = pr.u := le_antisymm (huh ▸ hth) htu
        have hlu : pc.l < pr.u := by
          have : (pc.l : ℝ) < pr.u := by rw [huh]; exact_mod_cast hlh
          exact_mod_cast this
        exact ⟨t, hxt, hT (le_min hth ht.le) hlu⟩
  obtain ⟨m, hxm, hGm⟩ := hm
  have hju' : ∀ p ∈ js, 0 ≤ p.1 := fun p hp => hju p hp
  have hG := slack_all_xJ (dJ := (((js.map fun p => |p.2|).sum / 2 : ℚ) : ℝ)) ht0 ht2
    (by exact_mod_cast hB1) (by exact_mod_cast hAe) (by exact_mod_cast herr)
    (jumpC_le_debit js hju' t ht0)
    (by
      have : (0 : ℚ) ≤ negOf (pr.P pc) := List.sum_nonneg fun y hy => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
        split_ifs with h
        · linarith
        · exact le_refl _
      exact_mod_cast this)
    (by exact_mod_cast hC) (by exact_mod_cast hu0) (by exact_mod_cast hu1)
    (by linarith) hGm hx0 hxm
  unfold pieceG
  unfold slackG at hG ⊢
  linarith

/-! ## Mixing jumps -/

def scaleJ (w : ℝ) (js : List (ℝ × ℝ)) : List (ℝ × ℝ) := js.map fun p => (p.1, w * p.2)

def mixJ : List VD → List (ℝ × ℝ)
  | [] => []
  | v :: vs => scaleJ v.w v.js ++ mixJ vs

theorem stepH_app (a b : List (ℝ × ℝ)) (t : ℝ) : stepH (a ++ b) t = stepH a t + stepH b t := by
  simp [stepH, List.map_append, List.sum_append]

theorem jumpQ_app (a b : List (ℝ × ℝ)) (t : ℝ) : jumpQ (a ++ b) t = jumpQ a t + jumpQ b t := by
  simp [jumpQ, List.map_append, List.sum_append]

theorem jumpC_app (a b : List (ℝ × ℝ)) (t : ℝ) : jumpC (a ++ b) t = jumpC a t + jumpC b t := by
  simp [jumpC, List.map_append, List.sum_append]

theorem stepH_scale (w : ℝ) (js : List (ℝ × ℝ)) (t : ℝ) :
    stepH (scaleJ w js) t = w * stepH js t := by
  induction js with
  | nil => simp [stepH, scaleJ]
  | cons p js ih =>
    simp only [stepH, scaleJ, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem jumpQ_scale (w : ℝ) (js : List (ℝ × ℝ)) (t : ℝ) :
    jumpQ (scaleJ w js) t = w * jumpQ js t := by
  induction js with
  | nil => simp [jumpQ, scaleJ]
  | cons p js ih =>
    simp only [jumpQ, scaleJ, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem jumpC_scale {w : ℝ} (hw : 0 ≤ w) (js : List (ℝ × ℝ)) (t : ℝ) :
    jumpC (scaleJ w js) t = w * jumpC js t := by
  induction js with
  | nil => simp [jumpC, scaleJ]
  | cons p js ih =>
    simp only [jumpC, scaleJ, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, abs_mul, abs_of_nonneg hw]; ring

theorem stepH_mix (vs : List VD) (t : ℝ) : stepH (mixJ vs) t = wsum vs (fun v => stepH v.js t) := by
  induction vs with
  | nil => simp [stepH, mixJ, wsum]
  | cons v vs ih => rw [mixJ, stepH_app, stepH_scale, wsum_cons, ih]

theorem jumpQ_mix (vs : List VD) (t : ℝ) : jumpQ (mixJ vs) t = wsum vs (fun v => jumpQ v.js t) := by
  induction vs with
  | nil => simp [jumpQ, mixJ, wsum]
  | cons v vs ih => rw [mixJ, jumpQ_app, jumpQ_scale, wsum_cons, ih]

theorem jumpC_mix (vs : List VD) (hw : ∀ v ∈ vs, 0 ≤ v.w) (t : ℝ) :
    jumpC (mixJ vs) t = wsum vs (fun v => jumpC v.js t) := by
  induction vs with
  | nil => simp [jumpC, mixJ, wsum]
  | cons v vs ih =>
    rw [mixJ, jumpC_app, jumpC_scale (hw v (by simp)), wsum_cons,
      ih (fun u hu => hw u (by simp [hu]))]

theorem mixJ_mem {vs : List VD} {p : ℝ × ℝ} (hp : p ∈ mixJ vs) :
    ∃ v ∈ vs, ∃ q ∈ v.js, p.1 = q.1 := by
  induction vs with
  | nil => simp [mixJ] at hp
  | cons v vs ih =>
    rw [mixJ, List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [scaleJ, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨v, by simp, q, hq, rfl⟩
    · obtain ⟨u, hu, q, hq, e⟩ := ih hp
      exact ⟨u, by simp [hu], q, hq, e⟩

/-! ## The reserve from vertex data with jumps -/

theorem reserve_of_verticesJ (K : ℕ → ℝ) (vs : List VD) (hw : ∀ v ∈ vs, 0 ≤ v.w)
    (hw1 : wsum vs (fun _ => 1) = 1) (r : ℕ → ℝ) (n : ℕ) (s g Abank C u0 u1 : ℝ)
    (hs0 : 0 < s) (hg : 0 < g) (hg3 : 3 * g < 1) (hn : (n : ℝ) + 1 ≤ 2 * s)
    (hK1 : ∀ a < n, 1 ≤ K a) (hr : ∀ a < n, 0 < r a)
    (hkv : ∀ v ∈ vs, ∀ a < n, 0 < v.kv a)
    (hKk : ∀ a < n, K a ≤ s * wsum vs (fun v => v.kv a))
    (hb : ∀ v ∈ vs, ∀ p ∈ v.hs, 0 ≤ p.2)
    (hju : ∀ v ∈ vs, ∀ p ∈ v.js, 0 ≤ p.1)
    (htan : ∀ v ∈ vs, ∀ a < n, phiH v.A v.B v.hs ((a : ℝ) / s) + stepH v.js ((a : ℝ) / s) ≤
      2 / r a - v.kv a / r a ^ 2 - g / (1 - g * ((a : ℝ) / s)))
    (herr0 : ∀ v ∈ vs, 0 ≤ v.err)
    (herr : ∀ v ∈ vs, ∀ a < n,
      -(phiH v.A v.B v.hs ((a : ℝ) / s) + stepH v.js ((a : ℝ) / s)) * (g / (1 - 3 * g)) ≤ v.err)
    (hA0 : 0 ≤ Abank) (hA1 : Abank < 1) (hC : 1 / (1 - Abank) ≤ C)
    (hA : Abank ≤ (1 / s) ^ 2 * (u0 + u1 * ((n : ℝ) / s)))
    (hF : ∀ v ∈ vs, 0 ≤ slackF v.A v.B v.hs v.err v.α C u0 u1 (1 / s) ((n : ℝ) / s) +
      jumpQ v.js ((n : ℝ) / s) - (1 / s) * jumpC v.js ((n : ℝ) / s)) :
    ((1 - Abank) ^ (n + 1))⁻¹ * (uniformProduct K (n + 1) 0 * Real.exp (-wsum vs VD.α)) ≤
      degreeProfile (g / s) (n + 1) := by
  have hkpos : ∀ a < n, 0 < wsum vs (fun v => v.kv a) :=
    fun a ha => wsum_pos vs hw hw1 _ (fun v hv => hkv v hv a ha)
  refine reserve_of_slack_jump K (fun a => wsum vs (fun v => v.kv a)) (wsum vs VD.A)
    (wsum vs VD.B) (mixH vs) (mixJ vs) ?_ ?_ n s g (wsum vs VD.err) (wsum vs VD.α) Abank C u0 u1
    hs0 hg hg3 hn hK1 hkpos hKk ?_ (wsum_nonneg vs hw _ herr0) ?_ hA0 hA1 hC hA ?_
  · intro p hp
    obtain ⟨v, hv, q, hq, e⟩ := mixH_mem hp
    rw [e]; exact hb v hv q hq
  · intro p hp
    obtain ⟨v, hv, q, hq, e⟩ := mixJ_mem hp
    rw [e]; exact hju v hv q hq
  · intro a ha
    rw [phiH_mix, stepH_mix, ← wsum_add]
    have h1 := wsum_le vs hw _ _ (fun v hv => htan v hv a ha)
    have e : wsum vs (fun v => 2 / r a - v.kv a / r a ^ 2 - g / (1 - g * ((a : ℝ) / s))) =
        2 / r a - wsum vs (fun v => v.kv a) / r a ^ 2 - g / (1 - g * ((a : ℝ) / s)) := by
      have e1 : (fun v : VD => 2 / r a - v.kv a / r a ^ 2 - g / (1 - g * ((a : ℝ) / s))) =
          fun v => (2 / r a - g / (1 - g * ((a : ℝ) / s))) + (-(1 / r a ^ 2)) * v.kv a := by
        funext v; ring
      rw [e1, wsum_add, wsum_const, wsum_smul, hw1]; ring
    have ht := tangent_le_recip (hr a ha) (hkpos a ha)
    linarith
  · intro a ha
    rw [phiH_mix, stepH_mix, ← wsum_add]
    have h1 := wsum_le vs hw _ _ (fun v hv => herr v hv a ha)
    have e : -wsum vs (fun v => phiH v.A v.B v.hs ((a : ℝ) / s) + stepH v.js ((a : ℝ) / s)) *
        (g / (1 - 3 * g)) = wsum vs (fun v =>
          -(phiH v.A v.B v.hs ((a : ℝ) / s) + stepH v.js ((a : ℝ) / s)) * (g / (1 - 3 * g))) := by
      have e1 : (fun v : VD =>
          -(phiH v.A v.B v.hs ((a : ℝ) / s) + stepH v.js ((a : ℝ) / s)) * (g / (1 - 3 * g))) =
          fun v => (-(g / (1 - 3 * g))) *
            (phiH v.A v.B v.hs ((a : ℝ) / s) + stepH v.js ((a : ℝ) / s)) := by
        funext v; ring
      rw [e1, wsum_smul]; ring
    rw [e]; exact h1
  · have hmix := slackF_mix vs hw hw1 C u0 u1 (1 / s) ((n : ℝ) / s)
    have h2 := wsum_nonneg vs hw _ hF
    have e1 : (fun v : VD => slackF v.A v.B v.hs v.err v.α C u0 u1 (1 / s) ((n : ℝ) / s) +
        jumpQ v.js ((n : ℝ) / s) - (1 / s) * jumpC v.js ((n : ℝ) / s)) =
        fun v => (slackF v.A v.B v.hs v.err v.α C u0 u1 (1 / s) ((n : ℝ) / s) +
          jumpQ v.js ((n : ℝ) / s)) + (-(1 / s)) * jumpC v.js ((n : ℝ) / s) := by
      funext v; ring
    rw [e1, wsum_add, wsum_add, wsum_smul, ← hmix, ← jumpQ_mix, ← jumpC_mix vs hw] at h2
    simp only
    unfold slackF at h2
    linarith

/-! ## Certificates with jumps -/

structure CertJ extends Cert where
  (js : List (ℚ × ℚ))

instance : Inhabited CertJ := ⟨⟨⟨0, 0, 0, 0, 0, 0, 0, 0, [], [], [], 0⟩, []⟩⟩

def walkFromJ (f : ℕ) (pr : Prof) (js : List (ℚ × ℚ)) : ℚ → List Piece → Bool
  | _, [] => false
  | s, [pc] => decide (pc.l = s) && decide (pc.h = 2) && (pr.Q pc).isEmpty && pieceOKJ f pr js pc
  | s, pc :: rest => decide (pc.l = s) && pieceOKJ f pr js pc && walkFromJ f pr js pc.h rest

def certHeadJ (c : Cert) (js : List (ℚ × ℚ)) : Bool :=
  decide (0 < c.g) && decide (3 * c.g < 1) && decide (1 ≤ c.S0) && decide (0 ≤ c.err) &&
  c.hs.all (fun p => decide (0 ≤ p.2)) &&
  decide (0 ≤ c.u0) && decide (0 ≤ c.u1) && decide ((c.u0 + 2 * c.u1) / c.S0 ^ 2 < 1) &&
  decide (1 / (1 - (c.u0 + 2 * c.u1) / c.S0 ^ 2) ≤ c.C) && js.all (fun p => decide (0 ≤ p.1))

/-- A certificate with jumps; without jumps, a profile certificate. -/
def certOKJ (c : CertJ) : Bool :=
  if c.js.isEmpty then certOK c.toCert else
    certHeadJ c.toCert c.js && cellsFrom (cellGoodJ c.g c.S0 c.A c.B c.err c.hs c.js) 0 c.cells &&
    walkFromJ c.fuel c.prof c.js 0 c.pieces

theorem cellGoodJ_nil (g S0 A B err : ℚ) (hs : List (ℚ × ℚ)) :
    cellGoodJ g S0 A B err hs [] = cellGood g S0 A B err hs := by
  funext c; simp [cellGoodJ, shiftQ, noJumpIn]

theorem cellGoodJ_lt {g S0 A B err : ℚ} {hs js : List (ℚ × ℚ)} {c : Cell}
    (hc : cellGoodJ g S0 A B err hs js c = true) : c.l < c.h := by
  simp only [cellGoodJ, Bool.and_eq_true] at hc
  exact cellGood_lt hc.1

theorem walkFromJ_sound2 (f : ℕ) (pr : Prof) (js : List (ℚ × ℚ)) : ∀ (ps : List Piece) (s : ℚ),
    walkFromJ f pr js s ps = true → ∀ t : ℝ, (s : ℝ) ≤ t → t ≤ 2 →
      ∃ pc ∈ ps, pieceOKJ f pr js pc = true ∧ (pc.l : ℝ) ≤ t ∧ t ≤ pc.h ∧
        (t < pc.h ∨ pc.h = 2) ∧
        (∀ p ∈ pr.P pc, (p.2 : ℝ) ≤ t) ∧ (∀ p ∈ pr.Q pc, t < (p.2 : ℝ))
  | [], s, h => by simp [walkFromJ] at h
  | [pc], s, h => by
    intro t hst ht2
    simp only [walkFromJ, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hl, hh⟩, hQ⟩, hok⟩ := h
    obtain ⟨_, _, _, hP, _⟩ := pieceOKJ_facts hok
    refine ⟨pc, by simp, hok, by rw [hl]; exact hst, by rw [hh]; exact_mod_cast ht2,
      Or.inr hh, fun p hp => ?_, by rw [hQ]; simp⟩
    have := hP p hp
    have : (p.2 : ℝ) ≤ pc.l := by exact_mod_cast this
    rw [hl] at this; linarith
  | pc :: pc' :: rest, s, h => by
    intro t hst ht2
    simp only [walkFromJ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hok⟩, hrest⟩ := h
    obtain ⟨_, _, _, hP, hQ⟩ := pieceOKJ_facts hok
    rcases lt_or_ge t (pc.h : ℝ) with hth | hth
    · refine ⟨pc, by simp, hok, by rw [hl]; exact hst, hth.le, Or.inl hth, fun p hp => ?_,
        fun p hp => ?_⟩
      · have : (p.2 : ℝ) ≤ pc.l := by exact_mod_cast hP p hp
        rw [hl] at this; linarith
      · have : (pc.h : ℝ) ≤ p.2 := by exact_mod_cast hQ p hp
        linarith
    · obtain ⟨q, hq, rest'⟩ := walkFromJ_sound2 f pr js (pc' :: rest) pc.h hrest t hth ht2
      exact ⟨q, List.mem_cons_of_mem _ hq, rest'⟩

/-- A cover of `[s, 2)` by half-open cells. -/
theorem cellsFrom_cover_lt (ok : Cell → Bool) (hlt : ∀ c, ok c = true → c.l < c.h) :
    ∀ (cs : List Cell) (s : ℚ), cellsFrom ok s cs = true → ∀ z : ℝ, (s : ℝ) ≤ z → z < 2 →
      ∃ c ∈ cs, ok c = true ∧ (c.l : ℝ) ≤ z ∧ z < c.h
  | [], s, h => by simp [cellsFrom] at h
  | [c], s, h => by
    intro z hs hz
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hh⟩, hok⟩ := h
    exact ⟨c, by simp, hok, by rw [hl]; exact hs, by rw [hh]; exact_mod_cast hz⟩
  | c :: c' :: rest, s, h => by
    intro z hs hz
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hok⟩, hrest⟩ := h
    rcases lt_or_ge z (c.h : ℝ) with hzh | hzh
    · exact ⟨c, by simp, hok, by rw [hl]; exact hs, hzh⟩
    · obtain ⟨d, hd, rest'⟩ := cellsFrom_cover_lt ok hlt (c' :: rest) c.h hrest z hzh hz
      exact ⟨d, List.mem_cons_of_mem _ hd, rest'⟩

theorem hF_of_slackJ {A B : ℚ} {P Q : List (ℚ × ℚ)} {err A0 A1 B0 B1 C u0 u1 α x t jq : ℝ}
    (hP : ∀ p ∈ P, (p.2 : ℝ) ≤ t) (hQ : ∀ p ∈ Q, t < (p.2 : ℝ))
    (hbonus : (A0 * t - A1) + x * (B1 - B0 * t) ≤ α * x)
    (hG : 0 ≤ slackG (evalP (Ipoly A B P) t) A (interOf A P) (slopeOf B P) err (negOf P)
      (momOf P) A0 A1 B0 B1 C u0 u1 x t + jq) :
    0 ≤ slackF A B (realH (P ++ Q)) err α C u0 u1 x t + jq := by
  obtain ⟨e1, e2, e3, e4⟩ := segment_values A B P Q t hP hQ
  unfold slackF
  rw [e1, e2, e3, e4]
  unfold slackG at hG
  linarith

/-- The cells of a certificate with jumps. -/
theorem certOKJ_cells {c : CertJ} (hc : certOKJ c = true) :
    cellsFrom (cellGoodJ c.g c.S0 c.A c.B c.err c.hs c.js) 0 c.cells = true := by
  by_cases hjs : c.js = []
  · have hc' : certOK c.toCert = true := by simpa [certOKJ, hjs] using hc
    rw [hjs, cellGoodJ_nil]
    simp only [certOK, Bool.and_eq_true] at hc'
    exact hc'.1.2
  · simp only [certOKJ, List.isEmpty_iff, hjs, if_false, Bool.and_eq_true] at hc
    exact hc.1.2

/-- What one certificate with jumps gives at a size `s` and a time `n/s`. -/
theorem certJ_facts (c : CertJ) (hc : certOKJ c = true) (s : ℝ) (hs : (c.S0 : ℝ) ≤ s) (n : ℕ)
    (hn1 : 1 ≤ n) (hn : (n : ℝ) + 1 ≤ 2 * s) (α : ℝ)
    (hbonus : ∀ pc ∈ c.pieces, (pc.l : ℝ) ≤ n / s → (n : ℝ) / s ≤ pc.h →
      ((n : ℝ) / s < pc.h ∨ pc.h = 2) →
      ((pc.A0 : ℝ) * (n / s) - pc.A1) + (1 / s) * (pc.B1 - pc.B0 * (n / s)) ≤ α * (1 / s)) :
    (∀ p ∈ realH c.hs, 0 ≤ p.2) ∧ (∀ p ∈ realJ c.js, 0 ≤ p.1) ∧ (0 : ℝ) ≤ c.err ∧
    (0 : ℝ) < c.g ∧ 3 * (c.g : ℝ) < 1 ∧
    (1 : ℝ) ≤ c.S0 ∧ (0 : ℝ) ≤ c.u0 ∧ (0 : ℝ) ≤ c.u1 ∧
    ((c.u0 : ℝ) + 2 * c.u1) / (c.S0 : ℝ) ^ 2 < 1 ∧
    1 / (1 - ((c.u0 : ℝ) + 2 * c.u1) / (c.S0 : ℝ) ^ 2) ≤ c.C ∧
    (∀ d ∈ c.cells, cellGoodJ c.g c.S0 c.A c.B c.err c.hs c.js d = true) ∧
    cellsFrom (cellGoodJ c.g c.S0 c.A c.B c.err c.hs c.js) 0 c.cells = true ∧
    0 ≤ slackF c.A c.B (realH c.hs) c.err α c.C c.u0 c.u1 (1 / s) ((n : ℝ) / s) +
      jumpQ (realJ c.js) ((n : ℝ) / s) - (1 / s) * jumpC (realJ c.js) ((n : ℝ) / s) := by
  by_cases hjs : c.js = []
  · have hc' : certOK c.toCert = true := by
      simpa [certOKJ, hjs] using hc
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
      cert_facts c.toCert hc' s hs n hn1 hn α hbonus
    rw [hjs, cellGoodJ_nil]
    refine ⟨a1, by simp [realJ], a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, ?_⟩
    simp only [realJ, List.map_nil, jumpQ, jumpC, List.sum_nil]
    linarith
  have hc' := hc
  simp only [certOKJ, List.isEmpty_iff, hjs, if_false, certHeadJ, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, and_assoc] at hc'
  obtain ⟨hg, hg3, hS0, herr, hlo, hu0, hu1, hden, hCC, hju, hcells, hwalk⟩ := hc'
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
    walkFromJ_sound2 c.fuel c.prof c.js c.pieces 0 hwalk t (by simpa using ht0) ht2
  have hGx := pieceOKJ_sound hok t hlt hth x (by positivity) hxt hxu
  have hb := hbonus pc hpc hlt hth hlast
  have hF := hF_of_slackJ (A := c.A) (B := c.B) (P := c.prof.P pc) (Q := c.prof.Q pc)
    (err := c.err) (A0 := pc.A0) (A1 := pc.A1) (B0 := pc.B0) (B1 := pc.B1) (C := c.C)
    (u0 := c.u0) (u1 := c.u1) (α := α) (x := x) (t := t)
    (jq := jumpQ (realJ c.js) t - x * jumpC (realJ c.js) t) hP hQ (by linarith)
    (by
      have e : pieceG c.prof pc x t = slackG (evalP (Ipoly c.A c.B (c.prof.P pc)) t) c.A
          (interOf c.A (c.prof.P pc)) (slopeOf c.B (c.prof.P pc)) c.err (negOf (c.prof.P pc))
          (momOf (c.prof.P pc)) pc.A0 pc.A1 pc.B0 pc.B1 c.C c.u0 c.u1 x t := rfl
      rw [e] at hGx; linarith)
  rw [prof_take_drop] at hF
  refine ⟨?_, ?_, by exact_mod_cast herr, by exact_mod_cast hg, by exact_mod_cast hg3, hS0',
    by exact_mod_cast hu0, by exact_mod_cast hu1, by exact_mod_cast hden,
    by exact_mod_cast hCC, cellsFrom_all _ c.cells 0 hcells, hcells, by linarith⟩
  · intro p hp
    simp only [realH, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    show (0 : ℝ) ≤ (q.2 : ℝ)
    exact_mod_cast hlo q hq
  · intro p hp
    simp only [realJ, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    show (0 : ℝ) ≤ (q.1 : ℝ)
    exact_mod_cast hju q hq

/-- A weighted vertex with jumps: weight, certificate, bonus. -/
abbrev WVJ := ℝ × CertJ × ℝ

/-- **Soundness of vertex certificates with jumps.** -/
theorem cert_sound_verticesJ (cs : List WVJ) (cells0 : List Cell) (g S0 C u0 u1 : ℚ)
    (hok : ∀ p ∈ cs, certOKJ p.2.1 = true ∧ 0 ≤ p.1 ∧ p.2.1.g = g ∧ p.2.1.S0 = S0 ∧
      p.2.1.C = C ∧ p.2.1.u0 = u0 ∧ p.2.1.u1 = u1 ∧ shapeEq p.2.1.cells cells0 = true)
    (hw1 : (cs.map fun p => p.1).sum = 1)
    (s : ℝ) (hs : (S0 : ℝ) ≤ s) (n : ℕ) (hn1 : 1 ≤ n) (hn : (n : ℝ) + 1 ≤ 2 * s) (K : ℕ → ℝ)
    (hK : ∀ a < n, 1 ≤ K a ∧ ∃ i < cells0.length, ((cells0[i]!).l : ℝ) ≤ a / s ∧
      (∀ p ∈ cs, InCell p.2.1.js (cells0[i]!).h ((a : ℝ) / s)) ∧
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
  have hfacts := fun p (hp : p ∈ cs) => certJ_facts p.2.1 (hok p hp).1 s
    (by rw [(hok p hp).2.2.2.1]; exact hs) n hn1 hn p.2.2 (hbonus p hp)
  obtain ⟨-, -, -, hg0, hg30, hS01, hu00, hu10, hden0, hCC0, -⟩ := hfacts p0 hp0
  obtain ⟨-, -, eg0, eS0, eC0, eu00, eu10, -⟩ := hok p0 hp0
  rw [eg0] at hg0 hg30; rw [eS0, eu00, eu10] at hden0; rw [eS0, eu00, eu10, eC0] at hCC0
  rw [eS0] at hS01; rw [eu00] at hu00; rw [eu10] at hu10
  have hs0 : 0 < s := by linarith
  choose! idx hidx hil hih hiK using fun a (ha : a < n) => (hK a ha).2
  let toV : WVJ → VD := fun p => ⟨p.1, p.2.1.A, p.2.1.B, p.2.1.err, p.2.2, realH p.2.1.hs,
    fun a => ((p.2.1.cells[idx a]!).α : ℝ) + (cells0[idx a]!).β * ((a : ℝ) / s),
    realJ p.2.1.js⟩
  set vs := cs.map toV with hvs
  have hwsum : ∀ f : VD → ℝ, wsum vs f = (cs.map fun p => p.1 * f (toV p)).sum := by
    intro f; simp only [wsum, hvs, List.map_map]; rfl
  have hmem : ∀ v ∈ vs, ∃ p ∈ cs, v = toV p := by
    intro v hv; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact ⟨p, hp, rfl⟩
  have hcell : ∀ p ∈ cs, ∀ a < n, cellGoodJ g S0 p.2.1.A p.2.1.B p.2.1.err p.2.1.hs p.2.1.js
      (p.2.1.cells[idx a]!) = true ∧ ((p.2.1.cells[idx a]!).l : ℝ) ≤ a / s ∧
      InCell p.2.1.js (p.2.1.cells[idx a]!).h ((a : ℝ) / s) ∧
      (p.2.1.cells[idx a]!).r = (cells0[idx a]!).r ∧
      (p.2.1.cells[idx a]!).β = (cells0[idx a]!).β := by
    intro p hp a ha
    obtain ⟨-, -, eg, eS, -, -, -, hsh⟩ := hok p hp
    obtain ⟨hlen, hget⟩ := shapeEq_facts hsh
    have hi : idx a < p.2.1.cells.length := by rw [hlen]; exact hidx a ha
    obtain ⟨e1, e2, e3, e4⟩ := hget _ hi
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hall, -⟩ := hfacts p hp
    have hgood := hall _ (getBang_mem hi)
    rw [eg, eS] at hgood
    refine ⟨hgood, ?_, ?_, e3, e4⟩
    · rw [e1]; exact hil a ha
    · rw [e2]; exact hih a ha p hp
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
  refine reserve_of_verticesJ K vs ?_ hw1' (fun a => ((cells0[idx a]!).r : ℝ)) n s g Abank C u0 u1
    hs0 hg0 hg30 hn (fun a ha => (hK a ha).1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA0 hA1 (hAC.trans hCC0) hA ?_
  · intro v hv; obtain ⟨p, hp, rfl⟩ := hmem v hv; exact (hok p hp).2.1
  · intro a ha
    obtain ⟨hgood, hl, hh, er, -⟩ := hcell p0 hp0 a ha
    have := (cellGoodJ_tangent hgood _ hl hh).2
    rw [er] at this; exact this
  · intro v hv a ha
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    obtain ⟨hgood, hl, hh, -, eβ⟩ := hcell p hp a ha
    have h1 := (cellGoodJ_sound hgood _ hl hh).1 s hs hS01 (hz2 a ha)
    show 0 < ((p.2.1.cells[idx a]!).α : ℝ) + (cells0[idx a]!).β * ((a : ℝ) / s)
    rw [← eβ]
    exact pos_of_mul_pos_right (by linarith) hs0.le
  · intro a ha
    rw [hwsum]; exact hiK a ha
  · intro v hv q hq
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    exact (hfacts p hp).1 q hq
  · intro v hv q hq
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    exact (hfacts p hp).2.1 q hq
  · intro v hv a ha
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    obtain ⟨hgood, hl, hh, er, eβ⟩ := hcell p hp a ha
    have := (cellGoodJ_tangent hgood _ hl hh).1
    unfold tangentT at this
    rw [er, eβ] at this
    show phiH p.2.1.A p.2.1.B (realH p.2.1.hs) ((a : ℝ) / s) + stepH (realJ p.2.1.js) ((a : ℝ) / s) ≤
      2 / (cells0[idx a]!).r - (((p.2.1.cells[idx a]!).α : ℝ) + (cells0[idx a]!).β * ((a : ℝ) / s)) /
        ((cells0[idx a]!).r : ℝ) ^ 2 - g / (1 - g * ((a : ℝ) / s))
    exact this
  · intro v hv; obtain ⟨p, hp, rfl⟩ := hmem v hv; exact (hfacts p hp).2.2.1
  · intro v hv a ha
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    obtain ⟨hgood, hl, hh, -, -⟩ := hcell p hp a ha
    exact (cellGoodJ_sound hgood _ hl hh).2
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := hmem v hv
    obtain ⟨-, -, -, -, eC, eu0, eu1, -⟩ := hok p hp
    have := (hfacts p hp).2.2.2.2.2.2.2.2.2.2.2.2
    rw [eC, eu0, eu1] at this
    exact this

end PoissonReserve.Paper1
