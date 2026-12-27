/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PoissonReserve.Paper1.WarmNatRec

/-!
# Bands on natural-number fractions

`ABonus.ok` integrates a piecewise polynomial over the breakpoints of a band, `segOK` integrates
the tail of a step function for every segment, and the early cells look for a segment that carries
them. Here these loops run on unnormalized fractions; the integral over a segment is written out,
since its integrand has degree at most two (three after multiplication by `z`). Each test implies
the original one.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open F

/-! ## Common denominators -/

/-- Numerator and denominator times `k`. -/
def up (k : ℕ) (x : F) : F := ⟨Nat.mul x.p k, Nat.mul x.n k, Nat.mul x.d k⟩

theorem up_rep {k : ℕ} {x : F} {q : ℚ} (hk : 0 < k) (h : F.Rep x q) : F.Rep (up k x) q := by
  refine ⟨Nat.mul_pos h.1 hk, ?_⟩
  simp only [up, Nat.mul_eq]; push_cast
  linear_combination (k : ℚ) * h.2

/-- The sum, over the same denominator when the two agree. -/
def addE (x y : F) : F :=
  bite (Nat.beq x.d y.d) ⟨Nat.add x.p y.p, Nat.add x.n y.n, x.d⟩ (x.add y)

theorem addE_rep {x y : F} {a b : ℚ} (hx : F.Rep x a) (hy : F.Rep y b) :
    F.Rep (addE x y) (a + b) := by
  unfold addE
  cases h : Nat.beq x.d y.d with
  | false => exact hx.add hy
  | true =>
    have e := Nat.eq_of_beq_eq_true h
    refine ⟨hx.1, ?_⟩
    have hy2 := hy.2
    rw [← e] at hy2
    simp only [bite_true, Nat.add_eq]; push_cast
    linear_combination hx.2 + hy2

def subE (x y : F) : F := addE x y.neg

theorem subE_rep {x y : F} {a b : ℚ} (hx : F.Rep x a) (hy : F.Rep y b) :
    F.Rep (subE x y) (a - b) := (addE_rep hx hy.neg).of_eq (by ring)

/-- The fraction over the denominator `D`, if this is a multiple of its own. -/
def atD (D : ℕ) (x : F) : F :=
  let k := Nat.div D x.d
  bite (Nat.ble 1 D &&& Nat.beq (Nat.mul x.d k) D) ⟨Nat.mul x.p k, Nat.mul x.n k, D⟩ x

theorem atD_rep {D : ℕ} {x : F} {q : ℚ} (h : F.Rep x q) : F.Rep (atD D x) q := by
  show F.Rep (bite (Nat.ble 1 D &&& Nat.beq (Nat.mul x.d (Nat.div D x.d)) D)
    ⟨Nat.mul x.p (Nat.div D x.d), Nat.mul x.n (Nat.div D x.d), D⟩ x) q
  generalize Nat.div D x.d = k
  cases hb : (Nat.ble 1 D &&& Nat.beq (Nat.mul x.d k) D) with
  | false => exact h
  | true =>
    rw [cand_eq_true] at hb
    have h2 := Nat.eq_of_beq_eq_true hb.2
    have h3 : (D : ℚ) = x.d * k := by rw [← h2, Nat.mul_eq]; push_cast; ring
    rw [bite_true]
    refine ⟨Nat.le_of_ble_eq_true hb.1, ?_⟩
    simp only [Nat.mul_eq]; push_cast
    rw [h3]; linear_combination (k : ℚ) * h.2

/-- A common multiple of `d` and the denominators of a list. -/
def lcmD (l : List ℚ) (d : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun d => d)
    (fun q _ ih d => ih (Nat.mul d (Nat.div q.den (Nat.gcd d q.den)))) l d

/-- A common multiple of `d` and the denominators of the values of a step function. -/
def lcmV (c : List (ℚ × ℚ)) (d : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun d => d)
    (fun q _ ih d => ih (Nat.mul d (Nat.div q.2.den (Nat.gcd d q.2.den)))) c d

/-! ## Step functions -/

/-- `stepQ v c z`. -/
def stepN (z : F) (c : List (ℚ × ℚ)) (v : ℚ) : F :=
  List.rec (motive := fun _ => ℚ → F) (fun v => ofQ v)
    (fun p _ ih v => bite (z.lt (ofQ p.1)) (ofQ v) (ih p.2)) c v

theorem stepN_rep {z : F} {q : ℚ} (hz : F.Rep z q) :
    ∀ (c : List (ℚ × ℚ)) (v : ℚ), F.Rep (stepN z c v) (stepQ v c q)
  | [], v => rep_ofQ v
  | (x, w) :: c, v => by
    show F.Rep (bite (z.lt (ofQ x)) (ofQ v) (stepN z c w)) _
    rw [stepQ]
    cases h : z.lt (ofQ x) with
    | true => rw [bite_true, ite_eq_left ((hz.lt_iff (rep_ofQ x)).1 h)]; exact rep_ofQ v
    | false =>
      rw [bite_false, ite_eq_right (fun e => by rw [(hz.lt_iff (rep_ofQ x)).2 e] at h; simp at h)]
      exact stepN_rep hz c w

/-- `decNN v c`. -/
def decN (c : List (ℚ × ℚ)) (v : ℚ) : Bool :=
  List.rec (motive := fun _ => ℚ → Bool) (fun v => (ofQ v).nonneg)
    (fun p _ ih v => (ofQ p.2).le (ofQ v) &&& ih p.2) c v

theorem decN_sound : ∀ (c : List (ℚ × ℚ)) (v : ℚ), decN c v = true → decNN v c = true
  | [], v, h => decide_eq_true ((rep_ofQ v).nonneg_iff.1 h)
  | (x, w) :: c, v, h => by
    have h' : ((ofQ w).le (ofQ v) &&& decN c w) = true := h
    rw [cand_eq_true, (rep_ofQ w).le_iff (rep_ofQ v)] at h'
    rw [decNN, decide_eq_true h'.1, decN_sound c w h'.2]; rfl

/-- `noCut a b c`. -/
def noCutN (a b : F) (c : List (ℚ × ℚ)) : Bool :=
  List.rec true (fun p _ ih => bite ((ofQ p.1).le a) true (b.le (ofQ p.1)) &&& ih) c

theorem or_of_bite {b c : Bool} {p q : Prop} (hb : b = true → p) (hc : c = true → q)
    (h : bite b true c = true) : p ∨ q := by
  cases b with
  | true => exact Or.inl (hb rfl)
  | false => exact Or.inr (hc h)

theorem noCutN_sound {x y : F} {a b : ℚ} (hx : F.Rep x a) (hy : F.Rep y b) :
    ∀ c : List (ℚ × ℚ), noCutN x y c = true → noCut a b c = true
  | [], _ => rfl
  | p :: c, h => by
    have h' : (bite ((ofQ p.1).le x) true (y.le (ofQ p.1)) &&& noCutN x y c) = true := h
    rw [cand_eq_true] at h'
    have h1 := or_of_bite ((rep_ofQ p.1).le_iff hx).1 (hy.le_iff (rep_ofQ p.1)).1 h'.1
    have h2 := noCutN_sound hx hy c h'.2
    rw [noCut] at h2 ⊢
    rw [List.all_cons, h2, decide_eq_true h1]; rfl

/-- `bpsLast (a :: l)`. -/
def lastR (l : List ℚ) (a : ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ → ℚ) (fun a => a) (fun b _ ih _ => ih b) l a

theorem lastR_eq : ∀ (l : List ℚ) (a : ℚ), lastR l a = bpsLast (a :: l)
  | [], _ => rfl
  | b :: l, a => by
    show lastR l b = _
    rw [lastR_eq l b, bpsLast]

/-! ## The integrals of a bonus -/

/-- `bpsOK bc (a :: l)`. -/
def bpsN (v : F) (Hc ec : List (ℚ × ℚ)) (l : List ℚ) (a : ℚ) : Bool :=
  List.rec (motive := fun _ => ℚ → Bool) (fun _ => true) (fun b _ ih a =>
    let x := ofQ a
    let y := ofQ b
    x.lt y &&& noCutN x y Hc &&& noCutN x y ec &&&
      bite (y.le v) true (v.le x &&& noCutN (x.sub v) (y.sub v) Hc) &&& ih b) l a

theorem bpsN_sound (bc : ABonus) : ∀ (l : List ℚ) (a : ℚ),
    bpsN (ofQ bc.v) bc.Hc bc.ec l a = true → ABonus.bpsOK bc (a :: l) = true
  | [], _, _ => rfl
  | b :: l, a, h => by
    have h' : ((ofQ a).lt (ofQ b) &&& noCutN (ofQ a) (ofQ b) bc.Hc &&&
      noCutN (ofQ a) (ofQ b) bc.ec &&& bite ((ofQ b).le (ofQ bc.v)) true
        ((ofQ bc.v).le (ofQ a) &&&
          noCutN ((ofQ a).sub (ofQ bc.v)) ((ofQ b).sub (ofQ bc.v)) bc.Hc) &&&
      bpsN (ofQ bc.v) bc.Hc bc.ec l b) = true := h
    simp only [cand_eq_true] at h'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h'
    have ra := rep_ofQ a
    have rb := rep_ofQ b
    have rv := rep_ofQ bc.v
    have h4' := or_of_bite (p := b ≤ bc.v) (q := bc.v ≤ a ∧ noCut (a - bc.v) (b - bc.v) bc.Hc = true)
      (rb.le_iff rv).1 (fun e => by
        rw [cand_eq_true] at e
        exact ⟨(rv.le_iff ra).1 e.1, noCutN_sound (ra.sub rv) (rb.sub rv) _ e.2⟩) h4
    have h4'' : (decide (b ≤ bc.v) ||
        (decide (bc.v ≤ a) && noCut (a - bc.v) (b - bc.v) bc.Hc)) = true := by
      rcases h4' with e | ⟨e1, e2⟩
      · rw [decide_eq_true e]; rfl
      · rw [decide_eq_true e1, e2]; exact Bool.or_true _
    rw [ABonus.bpsOK, decide_eq_true ((ra.lt_iff rb).1 h1), noCutN_sound ra rb _ h2,
      noCutN_sound ra rb _ h3, h4'', bpsN_sound bc l b h5]; rfl

/-- Four sums of integrals. -/
structure F4 where
  (a b c d : F)

/-- The integrals `integ1`, …, `integ4` over the segments of `a :: l`, where `Fa` is the primitive
at `a`. On a segment the primitive is `c + D₀ z - D₁ z²`, and the shifted density `h₀ - h₁ z`. The
breakpoints are taken over the denominator `Dx` and the values of the step functions over `Dh` and
`De`; the factors `up` then give the terms of every sum the same denominator. -/
def integN (Dx Dh De : ℕ) (v w0 w1 h0 : F) (H0 e0 : ℚ) (Hc ec : List (ℚ × ℚ)) (l : List ℚ) (a : ℚ)
    (Fa : F) : F4 :=
  List.rec (motive := fun _ => ℚ → F → F4) (fun _ _ => ⟨⟨0, 0, 1⟩, ⟨0, 0, 1⟩, ⟨0, 0, 1⟩, ⟨0, 0, 1⟩⟩)
    (fun b _ ih a Fa =>
      let x := atD Dx (ofQ a)
      let y := atD Dx (ofQ b)
      let m := (addE x y).divN 2
      let dm := atD Dh (stepN m Hc H0)
      let em := atD De (stepN m ec e0)
      let D0 := w0.mul dm
      let D1 := (w1.mul dm).divN 2
      let D0' := up (Nat.mul 2 Dx) D0
      let x2 := x.mul x
      let y2 := y.mul y
      let c := subE Fa (x.mul (subE D0' (D1.mul x)))
      let e1 := subE y x
      let e2 := (subE y2 x2).divN 2
      let e3 := (subE (y2.mul y) (x2.mul x)).divN 3
      let e4 := (subE (y2.mul y2) (x2.mul x2)).divN 4
      let r := ih b (addE c (y.mul (subE D0' (D1.mul y))))
      let g := bite (y.le v) (⟨h0, ⟨0, 0, 1⟩⟩ : F × F)
        (let hm := atD Dh (stepN (subE m v) Hc H0)
         ⟨(addE (up Dx w0) (w1.mul v)).mul hm, w1.mul hm⟩)
      ⟨addE (em.mul (subE (addE (up 3 (c.mul e1)) (up 3 (D0'.mul (e2)))) (up 2 (D1.mul e3)))) r.a,
        addE (em.mul (subE (addE (up 6 (c.mul e2)) (up 4 (D0'.mul e3))) (up 3 (D1.mul e4)))) r.b,
        addE (em.mul (subE (up 2 (g.1.mul e1)) (g.2.mul e2))) r.c,
        addE (em.mul (subE (up 3 (g.1.mul e2)) (up 2 (g.2.mul e3)))) r.d⟩) l a Fa

theorem integN_rep (bc : ABonus) {Dx : ℕ} (Dh De : ℕ) (hD : 0 < Dx) {h0 : F}
    (rh0 : F.Rep h0 (bc.w0 * stepQ bc.H0 bc.Hc 0)) {v w0 w1 : F} (rv : F.Rep v bc.v)
    (r0 : F.Rep w0 bc.w0) (r1 : F.Rep w1 bc.w1) :
    ∀ (l : List ℚ) (a : ℚ) (Fa : F) (fa : ℚ), F.Rep Fa fa →
    let r := integN Dx Dh De v w0 w1 h0 bc.H0 bc.e0 bc.Hc bc.ec l a Fa
    let S := ABonus.segData bc fa (a :: l)
    F.Rep r.a (segSum (S.map fun sd => (sd.a, sd.b, scaleP sd.em sd.Fp))) ∧
    F.Rep r.b (segSum (S.map fun sd => (sd.a, sd.b, mulP [0, 1] (scaleP sd.em sd.Fp)))) ∧
    F.Rep r.c (segSum (S.map fun sd => (sd.a, sd.b, scaleP sd.em sd.Hh))) ∧
    F.Rep r.d (segSum (S.map fun sd => (sd.a, sd.b, mulP [0, 1] (scaleP sd.em sd.Hh))))
  | [], a, Fa, fa, h => ⟨rep_zero, rep_zero, rep_zero, rep_zero⟩
  | b :: l, a, Fa, fa, h => by
    have ra := atD_rep (D := Dx) (rep_ofQ a)
    have rb := atD_rep (D := Dx) (rep_ofQ b)
    have rm : F.Rep ((addE (atD Dx (ofQ a)) (atD Dx (ofQ b))).divN 2) ((a + b) / 2) := by
      simpa using (addE_rep ra rb).divN (k := 2) (by norm_num)
    have rd := atD_rep (D := Dh) (stepN_rep rm bc.Hc bc.H0)
    have re := atD_rep (D := De) (stepN_rep rm bc.ec bc.e0)
    have rs := atD_rep (D := Dh) (stepN_rep (subE_rep rm rv) bc.Hc bc.H0)
    have rD0 := r0.mul rd
    have rD1 := (r1.mul rd).divN (k := 2) (by norm_num)
    have rD0' := up_rep (k := Nat.mul 2 Dx) (Nat.mul_pos (by norm_num) hD) rD0
    have rx2 := ra.mul ra
    have ry2 := rb.mul rb
    have rc := subE_rep h (ra.mul (subE_rep rD0' (rD1.mul ra)))
    have e1 := subE_rep rb ra
    have e2 := (subE_rep ry2 rx2).divN (k := 2) (by norm_num)
    have e3 := (subE_rep (ry2.mul rb) (rx2.mul ra)).divN (k := 3) (by norm_num)
    have e4 := (subE_rep (ry2.mul ry2) (rx2.mul rx2)).divN (k := 4) (by norm_num)
    obtain ⟨i1, i2, i3, i4⟩ := integN_rep bc Dh De hD rh0 rv r0 r1 l b _
      (fa + integQ (ABonus.segHp bc a b) a b)
      ((addE_rep rc (rb.mul (subE_rep rD0' (rD1.mul rb)))).of_eq (by
        simp only [ABonus.segHp, integQ, antiP, antiAux, integQ.evalQ']; push_cast; ring))
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (addE_rep (re.mul (subE_rep (addE_rep (up_rep (k := 3) (by norm_num) (rc.mul e1))
        (up_rep (k := 3) (by norm_num) (rD0'.mul e2)))
        (up_rep (k := 2) (by norm_num) (rD1.mul e3)))) i1).of_eq ?_
      simp only [ABonus.segData, List.map_cons, segSum]
      congr 1
      simp only [ABonus.segHp, integQ, antiP, antiAux, integQ.evalQ', evQ, addP, scaleP,
        List.map_cons, List.map_nil]
      push_cast; ring
    · refine (addE_rep (re.mul (subE_rep (addE_rep (up_rep (k := 6) (by norm_num) (rc.mul e2))
        (up_rep (k := 4) (by norm_num) (rD0'.mul e3)))
        (up_rep (k := 3) (by norm_num) (rD1.mul e4)))) i2).of_eq ?_
      simp only [ABonus.segData, List.map_cons, segSum]
      congr 1
      simp only [ABonus.segHp, integQ, antiP, antiAux, integQ.evalQ', evQ, addP, scaleP, mulP,
        List.map_cons, List.map_nil]
      push_cast; ring
    · simp only [ABonus.segData, List.map_cons, segSum]
      refine addE_rep ?_ i3
      cases hb : (atD Dx (ofQ b)).le v with
      | true =>
        rw [ite_eq_left ((rb.le_iff rv).1 hb)]
        refine (re.mul (subE_rep (up_rep (k := 2) (by norm_num) (rh0.mul e1))
          (rep_zero.mul e2))).of_eq ?_
        simp only [integQ, antiP, antiAux, integQ.evalQ', scaleP, List.map_cons, List.map_nil]
        push_cast; ring
      | false =>
        rw [ite_eq_right (fun e => by rw [(rb.le_iff rv).2 e] at hb; simp at hb)]
        refine (re.mul (subE_rep (up_rep (k := 2) (by norm_num)
          (((addE_rep (up_rep hD r0) (r1.mul rv)).mul rs).mul e1))
          ((r1.mul rs).mul e2))).of_eq ?_
        simp only [integQ, antiP, antiAux, integQ.evalQ', scaleP, List.map_cons, List.map_nil]
        push_cast; ring
    · simp only [ABonus.segData, List.map_cons, segSum]
      refine addE_rep ?_ i4
      cases hb : (atD Dx (ofQ b)).le v with
      | true =>
        rw [ite_eq_left ((rb.le_iff rv).1 hb)]
        refine (re.mul (subE_rep (up_rep (k := 3) (by norm_num) (rh0.mul e2))
          (up_rep (k := 2) (by norm_num) (rep_zero.mul e3)))).of_eq ?_
        simp only [integQ, antiP, antiAux, integQ.evalQ', scaleP, mulP, addP, List.map_cons,
          List.map_nil]
        push_cast; ring
      | false =>
        rw [ite_eq_right (fun e => by rw [(rb.le_iff rv).2 e] at hb; simp at hb)]
        refine (re.mul (subE_rep (up_rep (k := 3) (by norm_num)
          (((addE_rep (up_rep hD r0) (r1.mul rv)).mul rs).mul e2))
          (up_rep (k := 2) (by norm_num) ((r1.mul rs).mul e3)))).of_eq ?_
        simp only [integQ, antiP, antiAux, integQ.evalQ', scaleP, mulP, addP, List.map_cons,
          List.map_nil]
        push_cast; ring

/-- `ABonus.ok`. -/
def bonusOKN (bc : ABonus) : Bool :=
  List.rec false (fun a l _ =>
    let v := ofQ bc.v
    let w0 := ofQ bc.w0
    let w1 := ofQ bc.w1
    let L := ofQ bc.L
    isZ a &&& (ofQ (lastR l a)).eq L &&& bpsN v bc.Hc bc.ec l a &&& decN bc.Hc bc.H0 &&&
      decN bc.ec bc.e0 &&& L.nonneg &&& w1.nonneg &&& (w0.sub (w1.mul L)).nonneg &&&
      (let Dx := lcmD bc.bps bc.v.den
       let Dh := lcmV bc.Hc bc.H0.den
       let De := lcmV bc.ec bc.e0.den
       let Dw := Nat.mul w0.d (Nat.div w1.d (Nat.gcd w0.d w1.d))
       let w0' := atD Dw w0
       let r := integN Dx Dh De (atD Dx v) w0' (atD Dw w1)
          (up Dx (w0'.mul (atD Dh (stepN ⟨0, 0, 1⟩ bc.Hc bc.H0)))) bc.H0 bc.e0 bc.Hc bc.ec l a
          ⟨0, 0, 1⟩
       Nat.ble 1 Dx &&& (ofQ bc.A0).le r.a &&& r.b.le (ofQ bc.A1) &&& r.c.le (ofQ bc.B0) &&&
         (ofQ bc.B1).le r.d)) bc.bps

theorem bonusOK_of_nat {bc : ABonus} (h : bonusOKN bc = true) : bc.ok = true := by
  unfold bonusOKN at h
  rcases e : bc.bps with _ | ⟨a, l⟩
  · rw [e] at h; simp at h
  · rw [e] at h
    simp only [cand_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hD, h9, h10, h11, h12⟩ := h
    have hD := Nat.le_of_ble_eq_true hD
    obtain ⟨i1, i2, i3, i4⟩ := integN_rep bc _ _ hD
      (up_rep hD ((atD_rep (rep_ofQ _)).mul (atD_rep (stepN_rep rep_zero bc.Hc bc.H0))))
      (atD_rep (rep_ofQ _)) (atD_rep (rep_ofQ _)) (atD_rep (rep_ofQ _)) l a _ 0 rep_zero
    have ha := isZ_iff.1 h1
    rw [(rep_ofQ _).eq_iff (rep_ofQ _), lastR_eq] at h2
    rw [(rep_ofQ _).nonneg_iff] at h6 h7
    rw [((rep_ofQ _).sub ((rep_ofQ _).mul (rep_ofQ _))).nonneg_iff] at h8
    rw [(rep_ofQ _).le_iff i1] at h9
    rw [i2.le_iff (rep_ofQ _)] at h10
    rw [i3.le_iff (rep_ofQ _)] at h11
    rw [(rep_ofQ _).le_iff i4] at h12
    rw [← e] at h9 h10 h11 h12
    have b1 : bc.bps.head? = some 0 := by rw [e, ha]; rfl
    have b2 : bpsLast bc.bps = bc.L := by rw [e, h2]
    have b3 : ABonus.bpsOK bc bc.bps = true := by rw [e]; exact bpsN_sound bc l a h3
    simp only [ABonus.ok, b1, b2, b3, decN_sound _ _ h4, decN_sound _ _ h5, h6, h7, h8,
      decide_true, Bool.and_self, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h9, h10⟩, h11⟩, h12⟩

/-! ## Segments of a band -/

/-- The entries above `l`. -/
def filtR (l : F) (bps : List ℚ) : List ℚ :=
  List.rec [] (fun x _ ih => bite (l.lt (ofQ x)) (x :: ih) ih) bps

theorem filtR_eq (l : ℚ) : ∀ bps : List ℚ,
    filtR (ofQ l) bps = bps.filter (fun x => decide (l < x))
  | [] => rfl
  | x :: bps => by
    show bite ((ofQ l).lt (ofQ x)) (x :: filtR (ofQ l) bps) (filtR (ofQ l) bps) = _
    rw [filtR_eq l bps, List.filter_cons]
    cases h : (ofQ l).lt (ofQ x) with
    | true =>
      have e := ((rep_ofQ l).lt_iff (rep_ofQ x)).1 h
      simp only [e, decide_true, ite_true, bite_true]
    | false =>
      have e : ¬ l < x := fun e => by rw [((rep_ofQ l).lt_iff (rep_ofQ x)).2 e] at h; simp at h
      simp only [e, decide_false, bite_false, Bool.false_eq_true, ite_false]

/-- `tailOK ec (a :: l)`. -/
def tailN (ec : List (ℚ × ℚ)) (l : List ℚ) (a : ℚ) : Bool :=
  List.rec (motive := fun _ => ℚ → Bool) (fun _ => true) (fun b _ ih a =>
    let x := ofQ a
    let y := ofQ b
    x.lt y &&& noCutN x y ec &&& ih b) l a

theorem tailN_sound (ec : List (ℚ × ℚ)) : ∀ (l : List ℚ) (a : ℚ), tailN ec l a = true →
    tailOK ec (a :: l) = true
  | [], _, _ => rfl
  | b :: l, a, h => by
    have h' : ((ofQ a).lt (ofQ b) &&& noCutN (ofQ a) (ofQ b) ec &&& tailN ec l b) = true := h
    simp only [cand_eq_true] at h'
    rw [tailOK, decide_eq_true (((rep_ofQ a).lt_iff (rep_ofQ b)).1 h'.1),
      noCutN_sound (rep_ofQ a) (rep_ofQ b) _ h'.2.1, tailN_sound ec l b h'.2.2]; rfl

/-- `∫ (Tc - z) e(z)` over the segments of `a :: l`, with the breakpoints over the denominator `Dx`
and the values of `e` over `De`. -/
def tailIntN (Dx De : ℕ) (e0 : ℚ) (ec : List (ℚ × ℚ)) (Tc : F) (l : List ℚ) (a : ℚ) : F :=
  List.rec (motive := fun _ => ℚ → F) (fun _ => ⟨0, 0, 1⟩) (fun b _ ih a =>
    let x := atD Dx (ofQ a)
    let y := atD Dx (ofQ b)
    let m := (addE x y).divN 2
    addE ((atD De (stepN m ec e0)).mul ((subE y x).mul (subE Tc m))) (ih b)) l a

theorem tailIntN_rep (Dx De : ℕ) (e0 : ℚ) (ec : List (ℚ × ℚ)) {T : F} {Tc : ℚ} (hT : F.Rep T Tc) :
    ∀ (l : List ℚ) (a : ℚ),
      F.Rep (tailIntN Dx De e0 ec T l a) (segSum (tailSegs e0 ec Tc (a :: l)))
  | [], _ => rep_zero
  | b :: l, a => by
    have ra := atD_rep (D := Dx) (rep_ofQ a)
    have rb := atD_rep (D := Dx) (rep_ofQ b)
    have rm : F.Rep ((addE (atD Dx (ofQ a)) (atD Dx (ofQ b))).divN 2) ((a + b) / 2) := by
      simpa using (addE_rep ra rb).divN (k := 2) (by norm_num)
    refine (addE_rep ((atD_rep (D := De) (stepN_rep rm ec e0)).mul ((subE_rep rb ra).mul
      (subE_rep hT rm))) (tailIntN_rep Dx De e0 ec hT l b)).of_eq ?_
    simp only [tailSegs, segSum]
    congr 1
    simp only [integQ, antiP, antiAux, integQ.evalQ']
    push_cast; ring

/-- `max 0 x`. -/
def max0 (x : F) : F := bite x.nonneg x ⟨0, 0, 1⟩

theorem max0_rep {x : F} {a : ℚ} (hx : F.Rep x a) : F.Rep (max0 x) (max 0 a) := by
  unfold max0
  cases h : x.nonneg with
  | true => rw [bite_true, max_eq_right (hx.nonneg_iff.1 h)]; exact hx
  | false =>
    have : ¬ 0 ≤ a := fun e => by rw [hx.nonneg_iff.2 e] at h; simp at h
    rw [bite_false, max_eq_left (not_le.1 this).le]; exact rep_zero

theorem rep_48 : F.Rep ⟨1, 0, 48⟩ (1 / 48) := ⟨by norm_num, by norm_num⟩

/-- `segOK`. -/
def segN (b : ABand) (L : ℚ) (sg : ASeg) : Bool :=
  let one : F := ⟨1, 0, 1⟩
  let l := ofQ sg.l
  let τ := ofQ sg.τ
  let wb := ofQ sg.wb
  let U := ofQ sg.U
  let f := ofQ sg.f
  let E := ofQ sg.E
  let M := ofQ sg.M
  let k := ofQ sg.k
  let d := ofQ sg.d
  let u := ofQ sg.u
  let wp := ofQ b.wp
  let q := one.add (wb.mul U)
  let e2 := (⟨2, 0, 1⟩ : F).sub E
  let e2f := e2.mul f
  let s := (τ.mul wb).add (wp.mul M)
  let c := bite sg.jt (τ.sub (((e2.mul (ofQ sg.g)).mul U).mul (max0 (s.sub (ofQ sg.R)))))
    (τ.sub ((e2f.mul U).mul s))
  let pts := filtR l b.ab.bps
  l.nonneg &&& f.nonneg &&& ((f.mulN 2).mul q).le one &&& U.nonneg &&& wb.nonneg &&&
    ((f.mul U).mul M).le E &&& E.le one &&& τ.nonneg &&& c.nonneg &&&
    (stepN l b.ab.ec b.ab.e0).le (c.mul d) &&&
    (stepN l b.ab.Hc b.ab.H0).le ((e2f.divP M).add ((e2f.mul d).mul (M.sub u))) &&&
    u.le M &&& ((ofQ b.w0).sub ((ofQ b.w1).mul l)).le wb &&& d.nonneg &&&
    (d.mul (M.mul M)).le one &&& (⟨1, 0, 48⟩ : F).le k &&& M.pos &&& tailN b.ab.ec pts sg.l &&&
    (ofQ (lastR pts sg.l)).eq (ofQ L) &&&
    (let Dx := lcmD b.ab.bps b.Tc.den
     (tailIntN Dx (lcmV b.ab.ec b.ab.e0.den) b.ab.e0 b.ab.ec (atD (Nat.mul Dx 2) (ofQ b.Tc)) pts
      sg.l).le (((ofQ b.Tc).sub l).mul U)) &&&
    bite sg.jt (one.le (((ofQ sg.g).mulN 2).mul q) &&& (U.mul M).le ((E.mulN 2).mul q) &&&
      ((U.mul wp).mul M).le (τ.mul q) &&& (ofQ sg.Bm).nonneg &&&
      ((ofQ sg.R).mul q).le (((k.sub ⟨1, 0, 48⟩).mul (ofQ sg.Bm)).mul (U.mul wp))) true

theorem segN_sound {b : ABand} {L : ℚ} {sg : ASeg} (h : segN b L sg = true) :
    segOK b L sg = true := by
  simp only [segN, cand_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21⟩ := h
  have l := rep_ofQ sg.l
  have τ := rep_ofQ sg.τ
  have wb := rep_ofQ sg.wb
  have U := rep_ofQ sg.U
  have f := rep_ofQ sg.f
  have E := rep_ofQ sg.E
  have M := rep_ofQ sg.M
  have k := rep_ofQ sg.k
  have d := rep_ofQ sg.d
  have u := rep_ofQ sg.u
  have wp := rep_ofQ b.wp
  have g := rep_ofQ sg.g
  have R := rep_ofQ sg.R
  have Bm := rep_ofQ sg.Bm
  have q := rep_one.add (wb.mul U)
  have e2 := rep_two.sub E
  have s := (τ.mul wb).add (wp.mul M)
  have hc : F.Rep (bite sg.jt
      ((ofQ sg.τ).sub ((((((⟨2, 0, 1⟩ : F).sub (ofQ sg.E)).mul (ofQ sg.g)).mul (ofQ sg.U)).mul
        (max0 ((((ofQ sg.τ).mul (ofQ sg.wb)).add ((ofQ b.wp).mul (ofQ sg.M))).sub (ofQ sg.R))))))
      ((ofQ sg.τ).sub (((((⟨2, 0, 1⟩ : F).sub (ofQ sg.E)).mul (ofQ sg.f)).mul (ofQ sg.U)).mul
        (((ofQ sg.τ).mul (ofQ sg.wb)).add ((ofQ b.wp).mul (ofQ sg.M)))))) (sg.c b.wp) := by
    unfold ASeg.c
    cases hj : sg.jt with
    | true =>
      rw [bite_true, ite_eq_left rfl]
      exact τ.sub (((e2.mul g).mul U).mul (max0_rep (s.sub R)))
    | false =>
      rw [bite_false, ite_eq_right (by simp)]
      exact τ.sub (((e2.mul f).mul U).mul s)
  have hM := M.pos_iff.1 h17
  rw [l.nonneg_iff] at h1
  rw [f.nonneg_iff] at h2
  rw [((f.mulN 2).mul q).le_iff rep_one] at h3
  rw [U.nonneg_iff] at h4
  rw [wb.nonneg_iff] at h5
  rw [((f.mul U).mul M).le_iff E] at h6
  rw [E.le_iff rep_one] at h7
  rw [τ.nonneg_iff] at h8
  rw [hc.nonneg_iff] at h9
  rw [(stepN_rep l _ _).le_iff (hc.mul d)] at h10
  rw [(stepN_rep l _ _).le_iff
    (((e2.mul f).divP M hM).add (((e2.mul f).mul d).mul (M.sub u)))] at h11
  rw [u.le_iff M] at h12
  rw [((rep_ofQ b.w0).sub ((rep_ofQ b.w1).mul l)).le_iff wb] at h13
  rw [d.nonneg_iff] at h14
  rw [(d.mul (M.mul M)).le_iff rep_one] at h15
  rw [rep_48.le_iff k] at h16
  have hp : sg.l :: filtR (ofQ sg.l) b.ab.bps = sg.pts b.ab := by rw [filtR_eq]; rfl
  have h18 := tailN_sound _ _ _ h18
  rw [(rep_ofQ _).eq_iff (rep_ofQ _), lastR_eq, hp] at h19
  rw [(tailIntN_rep _ _ _ _ (atD_rep (rep_ofQ b.Tc)) _ _).le_iff (((rep_ofQ b.Tc).sub l).mul U), hp] at h20
  rw [hp] at h18
  have h3' : 2 * sg.f * (1 + sg.wb * sg.U) ≤ 1 := by push_cast at h3; linarith
  have h15' : sg.d * sg.M ^ 2 ≤ 1 := by rw [sq]; exact h15
  have hj : (!sg.jt || sg.jointOK b.wp) = true := by
    cases hj : sg.jt with
    | false => rfl
    | true =>
      rw [hj, bite_true] at h21
      simp only [cand_eq_true] at h21
      obtain ⟨j1, j2, j3, j4, j5⟩ := h21
      rw [rep_one.le_iff ((g.mulN 2).mul q)] at j1
      rw [(U.mul M).le_iff ((E.mulN 2).mul q)] at j2
      rw [((U.mul wp).mul M).le_iff (τ.mul q)] at j3
      rw [Bm.nonneg_iff] at j4
      rw [(R.mul q).le_iff (((k.sub rep_48).mul Bm).mul (U.mul wp))] at j5
      have j1' : 1 ≤ 2 * sg.g * (1 + sg.wb * sg.U) := by push_cast at j1; linarith
      have j2' : sg.U * sg.M ≤ 2 * sg.E * (1 + sg.wb * sg.U) := by push_cast at j2; linarith
      simp only [ASeg.jointOK, j1', j2', j3, j4, j5, decide_true, Bool.and_self, Bool.or_true]
  simp only [segOK, h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15', h16, h18,
    h19, h20, hj, decide_true, Bool.and_self]

/-! ## Early cells -/

/-- The residual credit `t` of price row `k`, with the validity of the row. -/
def rowT (k : ℕ) : F :=
  List.rec ⟨0, 1, 0⟩ (fun q _ _ => ⟨ip q.2.t, im q.2.t, Nat.mul q.1 q.1⟩) (dropR k Prices.linesOne)

/-- A segment of `segs` carries the cell with line `α + β z` on `[l, h]`, lower intercept `alo`. -/
def ecellN (segs : List ASeg) (l h alo α β t w0 w1 kk : F) : Bool :=
  let hl := alo.add (β.mul l)
  let hh := alo.add (β.mul h)
  let ul := α.add (β.mul l)
  let uh := α.add (β.mul h)
  let B := w0.sub (w1.mul h)
  Nat.ble 1 t.d &&& anyR (fun sg =>
    (ofQ sg.l).le l &&&
    (let τ := ofQ sg.τ
     let k := ofQ sg.k
     let u := ofQ sg.u
     τ.le t &&& k.le hl &&& k.le hh &&& ul.le u &&& uh.le u &&&
      kk.le (hl.sub (τ.mul l)) &&& kk.le (hh.sub (τ.mul h)) &&&
      bite sg.jt ((ofQ sg.Bm).le B) true)) segs

theorem rowT_rep {k : ℕ} (h : Nat.ble 1 (rowT k).d = true) :
    ∃ q, Prices.linesOne[k]? = some q ∧ F.Rep (rowT k) (normP q).t := by
  unfold rowT at h ⊢
  rw [dropR_eq] at h ⊢
  rcases e : Prices.linesOne.drop k with _ | ⟨q, r⟩
  · rw [e] at h; simp at h
  · rw [e] at h
    have hq : Prices.linesOne[k]? = some q := by
      have : (Prices.linesOne.drop k)[0]? = some q := by rw [e]; rfl
      simpa using this
    have hD : 1 ≤ Nat.mul q.1 q.1 := Nat.le_of_ble_eq_true h
    have hD' : (0 : ℚ) < (q.1 : ℚ) ^ 2 := by
      have : (0 : ℚ) < ((Nat.mul q.1 q.1 : ℕ) : ℚ) := by exact_mod_cast hD
      rw [Nat.mul_eq] at this; push_cast at this; rw [sq]; exact this
    refine ⟨q, hq, hD, ?_⟩
    simp only [Nat.mul_eq, normP]; push_cast
    rw [ip_sub_im, ← sq, div_mul_cancel₀ _ hD'.ne']

theorem ecellN_sound {segs : List ASeg} {l h alo α β w0 w1 kk : ℚ} {k : ℕ}
    (H : ecellN segs (ofQ l) (ofQ h) (ofQ alo) (ofQ α) (ofQ β) (rowT k) (ofQ w0) (ofQ w1) (ofQ kk)
      = true) :
    ∃ q, Prices.linesOne[k]? = some q ∧ ∃ sg ∈ segs, sg.l ≤ l ∧ sg.τ ≤ (normP q).t ∧
      sg.k ≤ alo + β * l ∧ sg.k ≤ alo + β * h ∧ α + β * l ≤ sg.u ∧ α + β * h ≤ sg.u ∧
      kk ≤ alo + (β - sg.τ) * l ∧ kk ≤ alo + (β - sg.τ) * h ∧
      (!sg.jt || decide (sg.Bm ≤ w0 - w1 * h)) = true := by
  simp only [ecellN, cand_eq_true] at H
  obtain ⟨H0, H⟩ := H
  obtain ⟨q, hq, rt⟩ := rowT_rep H0
  rw [anyR_eq, List.any_eq_true] at H
  obtain ⟨sg, hsg, H⟩ := H
  simp only [cand_eq_true] at H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  have rl := rep_ofQ l
  have rh := rep_ofQ h
  have ro := rep_ofQ alo
  have ra := rep_ofQ α
  have rb := rep_ofQ β
  have τ := rep_ofQ sg.τ
  have k := rep_ofQ sg.k
  have u := rep_ofQ sg.u
  rw [(rep_ofQ _).le_iff rl] at h1
  rw [τ.le_iff rt] at h2
  rw [k.le_iff (ro.add (rb.mul rl))] at h3
  rw [k.le_iff (ro.add (rb.mul rh))] at h4
  rw [(ra.add (rb.mul rl)).le_iff u] at h5
  rw [(ra.add (rb.mul rh)).le_iff u] at h6
  rw [(rep_ofQ kk).le_iff ((ro.add (rb.mul rl)).sub (τ.mul rl))] at h7
  rw [(rep_ofQ kk).le_iff ((ro.add (rb.mul rh)).sub (τ.mul rh))] at h8
  refine ⟨q, hq, sg, hsg, h1, h2, h3, h4, h5, h6, by linarith, by linarith, ?_⟩
  cases hj : sg.jt with
  | false => rfl
  | true =>
    rw [hj, bite_true, (rep_ofQ _).le_iff ((rep_ofQ w0).sub ((rep_ofQ w1).mul rh))] at h9
    simpa using h9

/-- `p` on every element. -/
def allR {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec true (fun a _ ih => p a &&& ih) l

theorem allR_sound {α : Type} {p r : α → Bool} (h : ∀ a, p a = true → r a = true) :
    ∀ l : List α, allR p l = true → l.all r = true
  | [], _ => rfl
  | a :: l, e => by
    have e' : (p a &&& allR p l) = true := e
    rw [cand_eq_true] at e'
    rw [List.all_cons, h a e'.1, allR_sound h l e'.2]; rfl

/-! ## Bands of the vertex records -/

def vbandSegsN (V : VRec) (vb : VBand) : Bool := allR (segN vb.b V.L) vb.b.segs

theorem vbandSegs_of_nat {V : VRec} {vb : VBand} (h : vbandSegsN V vb = true) :
    vbandSegs V vb = true := allR_sound (fun _ => segN_sound) _ h

def vbandCellsN (V : VRec) (vb : VBand) : Bool :=
  let L := ofQ V.L
  let w0 := ofQ vb.w0h
  let w1 := ofQ vb.b.w1
  let kk := ofQ vb.b.kk
  allR (fun vc =>
    let h := ofQ vc.c.h
    bite (h.le L) (ecellN vb.b.segs (ofQ vc.c.l) h (ofQ vc.alo) (ofQ vc.c.α) (ofQ vc.c.β)
      (rowT vc.k) w0 w1 kk) true) V.cells

theorem vbandCells_of_nat {V : VRec} {vb : VBand} (h : vbandCellsN V vb = true) :
    vbandCells V vb = true := by
  refine allR_sound (fun vc hc => ?_) _ h
  cases hb : (ofQ vc.c.h).le (ofQ V.L) with
  | false =>
    have : ¬ vc.c.h ≤ V.L := fun e => by rw [((rep_ofQ _).le_iff (rep_ofQ _)).2 e] at hb; simp at hb
    rw [decide_eq_false this]; rfl
  | true =>
    dsimp only at hc
    rw [hb, bite_true] at hc
    obtain ⟨q, hq, sg, hsg, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ecellN_sound hc
    have : vecellOK vb vc = true := by
      simp only [vecellOK, hq, List.any_eq_true]
      refine ⟨sg, hsg, ?_⟩
      simp only [vecellSeg, h1, h2, h3, h4, h5, h6, h7, h8, h9, decide_true, Bool.and_self]
    rw [this, Bool.or_true]

/-- `vbandHead` with the integrals of the two bonuses on fractions. -/
def vbandHeadN (V : VRec) (vb : VBand) : Bool :=
  bonusOKN vb.b.ab &&& bonusOKN vb.abh &&&
  (let b := vb.b
   let rc := resConst b.sib
   decide (b.ab.L = V.L) && decide (b.ab.v = 1 / 48) &&
   decide (b.ab.w0 = b.w0) && decide (b.ab.w1 = b.w1) &&
   decide (vb.abh.L = b.ab.L ∧ vb.abh.v = b.ab.v ∧ vb.abh.w0 = vb.w0h ∧ vb.abh.w1 = b.ab.w1 ∧
     vb.abh.H0 = b.ab.H0 ∧ vb.abh.Hc = b.ab.Hc ∧ vb.abh.e0 = b.ab.e0 ∧ vb.abh.ec = b.ab.ec) &&
   decide (1 / 4 ≤ b.lo) && decide (b.lo < b.Tc) && decide (b.Tc ≤ 2) && decide (V.L < b.lo) &&
   decide (0 ≤ b.wp) && decide (0 ≤ vb.w0h - (b.w1 + b.wp) * V.L) && decide (vb.w0h ≤ b.w0) &&
   decide (vb.w0h ≤ rc.1 + rc.2.1 * V.b0 - rc.2.2.1 * V.rhi) &&
   decide (b.w0 ≤ rc.1 + rc.2.1 * V.b0 - rc.2.2.1 * V.rlo) &&
   (V.jr || decide (b.w0 = vb.w0h)) &&
   decide (rc.2.2.2.1 ≤ b.w1) && decide (rc.2.2.2.2 ≤ b.wp) &&
   decide (1 < b.kk * 48))

theorem vbandHead_of_nat {V : VRec} {vb : VBand} (h : vbandHeadN V vb = true) :
    vbandHead V vb = true := by
  rw [vbandHeadN, cand_eq_true, cand_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Bool.and_eq_true] at h3
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩,
    a14⟩, a15⟩, a16⟩, a17⟩, a18⟩ := h3
  simp only [vbandHead, bonusOK_of_nat h1, bonusOK_of_nat h2, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, a15, a16, a17, a18, Bool.and_self]

/-! ## Bands of the adaptive records -/

def bandN (A : ARec) (b : ABand) : Bool :=
  bonusOKN b.ab &&&
  (decide (b.ab.L = A.L) && decide (b.ab.v = 1 / 48) && decide (b.ab.w0 = b.w0) &&
   decide (b.ab.w1 = b.w1) && decide (1 / 4 ≤ b.lo) && decide (b.lo ≤ b.Tc) && decide (b.Tc ≤ 2) &&
   decide (A.L < b.lo) && decide (0 ≤ b.wp) && decide (0 ≤ b.w0 - (b.w1 + b.wp) * A.L) &&
   decide (b.w0 ≤ (resConst b.sib).1 + (resConst b.sib).2.1 * A.b0 -
     (resConst b.sib).2.2.1 * A.rhi) &&
   decide ((resConst b.sib).2.2.2.1 ≤ b.w1) && decide ((resConst b.sib).2.2.2.2 ≤ b.wp) &&
   decide (1 < b.kk * 48)) &&& allR (segN b A.L) b.segs &&&
  (let L := ofQ A.L
   let w0 := ofQ b.w0
   let w1 := ofQ b.w1
   let kk := ofQ b.kk
   allR (fun tc =>
    let h := ofQ tc.c.h
    let α := ofQ tc.c.α
    bite (h.le L) (ecellN b.segs (ofQ tc.c.l) h α α (ofQ tc.c.β) (rowT tc.k) w0 w1 kk) true)
    A.tcells)

theorem bandOK_of_nat {A : ARec} {b : ABand} (h : bandN A b = true) : bandOK A b = true := by
  simp only [bandN, cand_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩,
    a14⟩ := h2
  have b1 : A.tcells.all (fun tc => !decide (tc.c.h ≤ A.L) || ecellOK b tc) = true := by
    refine allR_sound (fun tc hc => ?_) _ h4
    cases hb : (ofQ tc.c.h).le (ofQ A.L) with
    | false =>
      have : ¬ tc.c.h ≤ A.L := fun e => by
        rw [((rep_ofQ _).le_iff (rep_ofQ _)).2 e] at hb; simp at hb
      rw [decide_eq_false this]; rfl
    | true =>
      rw [hb, bite_true] at hc
      obtain ⟨q, hq, sg, hsg, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ecellN_sound hc
      have : ecellOK b tc = true := by
        simp only [ecellOK, hq, List.any_eq_true]
        refine ⟨sg, hsg, ?_⟩
        simp only [ecellSeg, h1, h2, h3, h4, h5, h6, h7, h8, h9, decide_true, Bool.and_self]
      rw [this, Bool.or_true]
  simp only [bandOK, bonusOK_of_nat h1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    allR_sound (fun _ => segN_sound) _ h3, b1, Bool.and_self]

def arecBandsN (A : ARec) : Bool := allR (bandN A) A.bands

theorem arecBands_of_nat {A : ARec} (h : arecBandsN A = true) : arecBands A = true :=
  allR_sound (fun _ => bandOK_of_nat) _ h

end PoissonReserve.Paper1
