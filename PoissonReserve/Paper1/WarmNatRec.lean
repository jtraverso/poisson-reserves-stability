/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PoissonReserve.Paper1.WarmNat
public import PoissonReserve.Paper1.WarmVertexSplit
public import PoissonReserve.Paper1.WarmAdaptiveSplit

/-!
# Headers, price rows and bonuses on natural-number fractions

`certHead`, `vertRest`, `recRest` and `arecRest` read every hinge, cell and piece of a record. Here
their loops over the hinges, the cells and the pieces run on unnormalized fractions, and the price
row of a cell is looked up only when its index changes. Each test implies the original one.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open F

/-! ## Hinges -/

/-- The hinge positions are nondecreasing from `x` on. -/
def sortN (hs : List (ℚ × ℚ)) (x : F) : Bool :=
  List.rec (motive := fun _ => F → Bool) (fun _ => true)
    (fun p _ ih x => x.le (ofQ p.2) &&& ih (ofQ p.2)) hs x

/-- The part of `certHead` that does not read the hinges. -/
def headConst (c : Cert) : Bool :=
  decide (0 < c.g) && decide (3 * c.g < 1) && decide (1 ≤ c.S0) && decide (0 ≤ c.err) &&
  decide (0 ≤ c.u0) && decide (0 ≤ c.u1) && decide ((c.u0 + 2 * c.u1) / c.S0 ^ 2 < 1) &&
  decide (1 / (1 - (c.u0 + 2 * c.u1) / c.S0 ^ 2) ≤ c.C)

def certHeadN (c : Cert) : Bool := headConst c &&& sortN c.hs ⟨0, 0, 1⟩

theorem sortN_sound : ∀ (hs : List (ℚ × ℚ)) (x : F) (z : ℚ), F.Rep x z → 0 ≤ z →
    sortN hs x = true → (∀ p ∈ hs, 0 ≤ p.2) ∧ sortedPos hs = true ∧ (∀ p ∈ hs.head?, z ≤ p.2)
  | [], _, _, _, _, _ => by simp [sortedPos]
  | p :: hs, x, z, hx, hz, h => by
    have h' : (x.le (ofQ p.2) &&& sortN hs (ofQ p.2)) = true := h
    rw [cand_eq_true, hx.le_iff (rep_ofQ p.2)] at h'
    obtain ⟨h1, h2, h3⟩ := sortN_sound hs _ _ (rep_ofQ p.2) (hz.trans h'.1) h'.2
    refine ⟨?_, ?_, by simpa using h'.1⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hz.trans h'.1
      · exact h1 q hq
    · cases hs with
      | nil => rfl
      | cons q r =>
        simp only [sortedPos, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h3 q (by simp), h2⟩

theorem certHead_of_nat {c : Cert} (h : certHeadN c = true) : certHead c = true := by
  rw [certHeadN, cand_eq_true] at h
  obtain ⟨h1, h2, -⟩ := sortN_sound _ _ _ rep_zero le_rfl h.2
  have h3 : c.hs.all (fun p => decide (0 ≤ p.2)) = true := by
    rw [List.all_eq_true]; exact fun p hp => decide_eq_true (h1 p hp)
  have h0 := h.1
  simp only [headConst, Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h0
  simp only [certHead, a1, a2, a3, a4, a5, a6, a7, a8, h2, h3, Bool.and_self]

def certHeadJSN (c : CertJ) : Bool :=
  headConst c.toCert &&& sortN c.hs ⟨0, 0, 1⟩ &&& jposOK c.js &&& isConsR c.js

theorem certHeadJS_of_nat {c : CertJ} (h : certHeadJSN c = true) : certHeadJS c = true := by
  simp only [certHeadJSN, cand_eq_true] at h
  obtain ⟨h0, h2, h4, h5⟩ := h
  obtain ⟨h1, h2, -⟩ := sortN_sound _ _ _ rep_zero le_rfl h2
  have h3 : c.hs.all (fun p => decide (0 ≤ p.2)) = true := by
    rw [List.all_eq_true]; exact fun p hp => decide_eq_true (h1 p hp)
  have h6 : (!c.js.isEmpty) = true := by
    have := isConsR_iff.1 h5
    cases hj : c.js with
    | nil => exact absurd hj this
    | cons a l => rfl
  simp only [headConst, Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h0
  simp only [certHeadJS, certHeadJ, a1, a2, a3, a4, a5, a6, a7, a8, h2, h3, jposOK_sound h4, h6,
    Bool.and_self]

/-! ## Price rows -/

/-- A price row on the box: `ok` records the sign conditions, `I + sl z` is the line. -/
structure LnF where
  (ok : Bool) (I sl : F)

/-- A normalized price as fractions over `D²`. -/
structure NPF where
  (d u w qh vB : F)

/-- Line `k` of the price table, with intercept `mkI`. -/
def lineN (mkI : NPF → F) (k : ℕ) : LnF :=
  List.rec ⟨false, ⟨0, 0, 1⟩, ⟨0, 0, 1⟩⟩ (fun q _ _ =>
    let D := Nat.mul q.1 q.1
    let g := fun z : ℤ => (⟨ip z, im z, D⟩ : F)
    let np : NPF := ⟨g q.2.d, g q.2.u, g q.2.w, g q.2.qh, g q.2.vB⟩
    ⟨Nat.ble 1 D &&& np.w.nonneg &&& (g q.2.t).nonneg, mkI np, np.u.sub np.w⟩)
    (dropR k Prices.linesOne)

/-- `np` on fractions represents the normalized price. -/
structure NPF.Rep (x : NPF) (np : NP) : Prop where
  d : F.Rep x.d np.d
  u : F.Rep x.u np.u
  w : F.Rep x.w np.w
  qh : F.Rep x.qh np.qh
  vB : F.Rep x.vB np.vB

/-- What an accepted line stands for. -/
def LnF.Good (L : LnF) (I : NP → ℚ) (k : ℕ) : Prop :=
  L.ok = true → ∃ q, Prices.linesOne[k]? = some q ∧ 0 ≤ (normP q).w ∧ 0 ≤ (normP q).t ∧
    F.Rep L.I (I (normP q)) ∧ F.Rep L.sl ((normP q).u - (normP q).w)

theorem lineN_good {mkI : NPF → F} {I : NP → ℚ}
    (hI : ∀ x np, NPF.Rep x np → F.Rep (mkI x) (I np)) (k : ℕ) : (lineN mkI k).Good I k := by
  intro h
  unfold lineN at h ⊢
  rw [dropR_eq] at h ⊢
  rcases e : Prices.linesOne.drop k with _ | ⟨q, r⟩
  · rw [e] at h; simp at h
  · rw [e] at h
    have hq : Prices.linesOne[k]? = some q := by
      have : (Prices.linesOne.drop k)[0]? = some q := by rw [e]; rfl
      simpa using this
    have h' : (Nat.ble 1 (Nat.mul q.1 q.1) &&& (⟨ip q.2.w, im q.2.w, Nat.mul q.1 q.1⟩ : F).nonneg &&&
      (⟨ip q.2.t, im q.2.t, Nat.mul q.1 q.1⟩ : F).nonneg) = true := h
    simp only [cand_eq_true, Nat.ble_eq] at h'
    obtain ⟨hD, hw, ht⟩ := h'
    have hD' : (0 : ℚ) < (q.1 : ℚ) ^ 2 := by
      have : (0 : ℚ) < ((Nat.mul q.1 q.1 : ℕ) : ℚ) := by exact_mod_cast hD
      rw [Nat.mul_eq] at this; push_cast at this; rw [sq]; exact this
    have g : ∀ z : ℤ, F.Rep ⟨ip z, im z, Nat.mul q.1 q.1⟩ ((z : ℚ) / (q.1 : ℚ) ^ 2) := by
      intro z
      refine ⟨hD, ?_⟩
      simp only [Nat.mul_eq]; push_cast
      rw [ip_sub_im, ← sq, div_mul_cancel₀ _ hD'.ne']
    have hnp : NPF.Rep ⟨⟨ip q.2.d, im q.2.d, Nat.mul q.1 q.1⟩, ⟨ip q.2.u, im q.2.u, Nat.mul q.1 q.1⟩,
        ⟨ip q.2.w, im q.2.w, Nat.mul q.1 q.1⟩, ⟨ip q.2.qh, im q.2.qh, Nat.mul q.1 q.1⟩,
        ⟨ip q.2.vB, im q.2.vB, Nat.mul q.1 q.1⟩⟩ (normP q) := ⟨g _, g _, g _, g _, g _⟩
    exact ⟨q, hq, (g _).nonneg_iff.1 hw, (g _).nonneg_iff.1 ht, hI _ _ hnp, hnp.u.sub hnp.w⟩

/-- `L.I + L.sl z ≤ α + β z` at both ends. -/
def lineOK (L : LnF) (l h α β : F) : Bool :=
  L.ok &&& (L.I.add (L.sl.mul l)).le (α.add (β.mul l)) &&& (L.I.add (L.sl.mul h)).le (α.add (β.mul h))

/-! ## Cells of a warm record -/

/-- Loop over the timed cells and the certificate cells, with the last price row `L` of index `k`.
`slow` is the original test, for the cells with a time restriction; `ext` the extra condition of the
other cells. -/
def tcellsN (mkI : NPF → F) (slow : TCell → Bool) (ext : F → F → Bool) (ts : List TCell) :
    List Cell → ℕ → LnF → Bool :=
  List.rec (motive := fun _ => List Cell → ℕ → LnF → Bool) (fun cs _ _ => isNilR cs)
    (fun tc _ ih cs k L => List.rec false (fun c cs' _ =>
      let l := ofQ tc.c.l
      let h := ofQ tc.c.h
      let α := ofQ tc.c.α
      let β := ofQ tc.c.β
      (ofQ c.l).eq l &&& (ofQ c.h).eq h &&& (ofQ c.r).eq (ofQ tc.c.r) &&& (ofQ c.α).eq α &&&
      (ofQ c.β).eq β &&&
      bite tc.early (slow tc &&& ih cs' k L)
        (ext l h &&& bite (Nat.beq tc.k k) (lineOK L l h α β &&& ih cs' k L)
          (let L' := lineN mkI tc.k
           lineOK L' l h α β &&& ih cs' tc.k L'))) cs) ts

theorem cell_eq {c d : Cell} (h1 : c.l = d.l) (h2 : c.h = d.h) (h3 : c.r = d.r) (h4 : c.α = d.α)
    (h5 : c.β = d.β) : c = d := by
  cases c; cases d; simp_all

theorem tcellsN_sound {mkI : NPF → F} {I : NP → ℚ}
    (hI : ∀ x np, NPF.Rep x np → F.Rep (mkI x) (I np)) {slow ok : TCell → Bool}
    {ext : F → F → Bool} (hslow : ∀ tc, slow tc = true → ok tc = true)
    (hok : ∀ tc : TCell, tc.early = false → ext (ofQ tc.c.l) (ofQ tc.c.h) = true →
      (∃ q, Prices.linesOne[tc.k]? = some q ∧ 0 ≤ (normP q).w ∧ 0 ≤ (normP q).t ∧
        I (normP q) + ((normP q).u - (normP q).w) * tc.c.l ≤ tc.c.α + tc.c.β * tc.c.l ∧
        I (normP q) + ((normP q).u - (normP q).w) * tc.c.h ≤ tc.c.α + tc.c.β * tc.c.h) →
      ok tc = true) :
    ∀ (ts : List TCell) (cs : List Cell) (k : ℕ) (L : LnF), L.Good I k →
      tcellsN mkI slow ext ts cs k L = true →
      cs = ts.map TCell.c ∧ ts.all ok = true
  | [], cs, k, L, _, h => ⟨isNilR_iff.1 h, rfl⟩
  | tc :: ts, [], k, L, _, h => by simp [tcellsN] at h
  | tc :: ts, c :: cs, k, L, hL, h => by
    have h' : ((ofQ c.l).eq (ofQ tc.c.l) &&& (ofQ c.h).eq (ofQ tc.c.h) &&&
        (ofQ c.r).eq (ofQ tc.c.r) &&& (ofQ c.α).eq (ofQ tc.c.α) &&& (ofQ c.β).eq (ofQ tc.c.β) &&&
        bite tc.early (slow tc &&& tcellsN mkI slow ext ts cs k L)
          (ext (ofQ tc.c.l) (ofQ tc.c.h) &&& bite (Nat.beq tc.k k)
            (lineOK L (ofQ tc.c.l) (ofQ tc.c.h) (ofQ tc.c.α) (ofQ tc.c.β) &&&
              tcellsN mkI slow ext ts cs k L)
            (lineOK (lineN mkI tc.k) (ofQ tc.c.l) (ofQ tc.c.h) (ofQ tc.c.α) (ofQ tc.c.β) &&&
              tcellsN mkI slow ext ts cs tc.k (lineN mkI tc.k)))) = true := h
    simp only [cand_eq_true, (rep_ofQ _).eq_iff (rep_ofQ _)] at h'
    obtain ⟨e1, e2, e3, e4, e5, h'⟩ := h'
    have ec := cell_eq e1 e2 e3 e4 e5
    have line : ∀ (k' : ℕ) (L' : LnF), L'.Good I k' → tc.k = k' →
        lineOK L' (ofQ tc.c.l) (ofQ tc.c.h) (ofQ tc.c.α) (ofQ tc.c.β) = true →
        tc.early = false → ext (ofQ tc.c.l) (ofQ tc.c.h) = true → ok tc = true := by
      intro k' L' hL' hk' hl he hx
      simp only [lineOK, cand_eq_true] at hl
      obtain ⟨g1, g2, g3⟩ := hl
      obtain ⟨q, hq, hw, ht, rI, rs⟩ := hL' g1
      have rl := rep_ofQ tc.c.l
      have rh := rep_ofQ tc.c.h
      have ra := rep_ofQ tc.c.α
      have rb := rep_ofQ tc.c.β
      rw [(rI.add (rs.mul rl)).le_iff (ra.add (rb.mul rl))] at g2
      rw [(rI.add (rs.mul rh)).le_iff (ra.add (rb.mul rh))] at g3
      exact hok tc he hx ⟨q, hk' ▸ hq, hw, ht, g2, g3⟩
    have fin : ∀ (k' : ℕ) (L' : LnF), L'.Good I k' → ok tc = true →
        tcellsN mkI slow ext ts cs k' L' = true →
        c :: cs = (tc :: ts).map TCell.c ∧ (tc :: ts).all ok = true := by
      intro k' L' hL' ho hr
      obtain ⟨i1, i2⟩ := tcellsN_sound hI hslow hok ts cs k' L' hL' hr
      exact ⟨by rw [List.map_cons, ← i1, ec], by rw [List.all_cons, ho, i2]; rfl⟩
    cases he : tc.early with
    | true =>
      rw [he, bite_true, cand_eq_true] at h'
      exact fin k L hL (hslow tc h'.1) h'.2
    | false =>
      rw [he, bite_false, cand_eq_true] at h'
      obtain ⟨hx, h'⟩ := h'
      cases hk : Nat.beq tc.k k with
      | true =>
        rw [hk, bite_true, cand_eq_true] at h'
        exact fin k L hL (line k L hL (Nat.eq_of_beq_eq_true hk) h'.1 he hx) h'.2
      | false =>
        rw [hk, bite_false, cand_eq_true] at h'
        exact fin _ _ (lineN_good hI _) (line _ _ (lineN_good hI _) rfl h'.1 he hx) h'.2

/-- `max a b`. -/
def maxF (a b : F) : F := bite (a.le b) b a

theorem maxF_rep {x y : F} {a b : ℚ} (hx : F.Rep x a) (hy : F.Rep y b) :
    F.Rep (maxF x y) (qmax a b) := by
  unfold maxF qmax
  cases h : x.le y with
  | true => rw [bite_true, ite_eq_left ((hx.le_iff hy).1 h)]; exact hy
  | false =>
    rw [bite_false, ite_eq_right (fun e => by rw [(hx.le_iff hy).2 e] at h; simp at h)]; exact hx

/-- `boxI` on fractions. -/
def boxF (rlo q0 q1 b0 b1 : F) (np : NPF) : F :=
  ((np.d.add (np.w.mulN 2)).sub (np.w.mul rlo)).add
    ((maxF ((np.qh.mulN 2).mul q0) ((np.qh.mulN 2).mul q1)).add
      (maxF (np.vB.mul b0) (np.vB.mul b1)))

theorem boxF_rep (R : WRec) (x : NPF) (np : NP) (h : NPF.Rep x np) :
    F.Rep (boxF (ofQ R.rlo) (ofQ R.q0) (ofQ R.q1) (ofQ R.b0) (ofQ R.b1) x) (boxI R np) := by
  have q2 := (h.qh.mulN 2).of_eq (b := 2 * np.qh) (by push_cast; ring)
  exact (((h.d.add (h.w.mulN 2)).sub (h.w.mul (rep_ofQ R.rlo))).add
    ((maxF_rep (q2.mul (rep_ofQ R.q0)) (q2.mul (rep_ofQ R.q1))).add
      (maxF_rep (h.vB.mul (rep_ofQ R.b0)) (h.vB.mul (rep_ofQ R.b1))))).of_eq
    (by unfold boxI; push_cast; ring)

/-! ## Bonuses of the pieces -/

def isZ (q : ℚ) : Bool := let x := ofQ q; Nat.beq (Nat.add x.p x.n) 0

theorem isZ_iff {q : ℚ} : isZ q = true ↔ q = 0 := by
  have h := rep_ofQ q
  have hd := h.d_pos
  simp only [isZ, Nat.beq_eq, Nat.add_eq, Nat.add_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have := h.2; rw [h1, h2] at this
    simpa [hd.ne'] using this
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- The four bonus coefficients vanish. -/
def zeroB (pc : Piece) : Bool := isZ pc.A0 &&& isZ pc.A1 &&& isZ pc.B0 &&& isZ pc.B1

theorem zeroB_sound {pc : Piece} (h : zeroB pc = true) : zeroBonus pc = true := by
  simp only [zeroB, cand_eq_true, isZ_iff] at h
  exact decide_eq_true h

/-- A piece inside `[lo, hi]` with bonus coefficients `A0, A1, B0, B1`. -/
def sameB (lo hi A0 A1 B0 B1 : F) (pc : Piece) : Bool :=
  lo.le (ofQ pc.l) &&& (ofQ pc.h).le hi &&& (ofQ pc.A0).eq A0 &&& (ofQ pc.A1).eq A1 &&&
    (ofQ pc.B0).eq B0 &&& (ofQ pc.B1).eq B1

theorem sameB_iff {lo hi A0 A1 B0 B1 : ℚ} {pc : Piece} :
    sameB (ofQ lo) (ofQ hi) (ofQ A0) (ofQ A1) (ofQ B0) (ofQ B1) pc = true ↔
      lo ≤ pc.l ∧ pc.h ≤ hi ∧ pc.A0 = A0 ∧ pc.A1 = A1 ∧ pc.B0 = B0 ∧ pc.B1 = B1 := by
  simp only [sameB, cand_eq_true, (rep_ofQ _).eq_iff (rep_ofQ _), (rep_ofQ _).le_iff (rep_ofQ _)]

/-- Every piece has no bonus or passes `f`. -/
def bonusN (f : Piece → Bool) (ps : List Piece) : Bool :=
  List.rec true (fun pc _ ih => bite (zeroB pc) true (f pc) &&& ih) ps

theorem bonusN_sound {f ok : Piece → Bool} (h0 : ∀ pc, zeroBonus pc = true → ok pc = true)
    (hf : ∀ pc, f pc = true → ok pc = true) : ∀ {ps : List Piece}, bonusN f ps = true →
      ps.all ok = true
  | [], _ => rfl
  | pc :: ps, h => by
    have h' : (bite (zeroB pc) true (f pc) &&& bonusN f ps) = true := h
    rw [cand_eq_true] at h'
    have : ok pc = true := by
      cases hz : zeroB pc with
      | true => exact h0 pc (zeroB_sound hz)
      | false => rw [hz, bite_false] at h'; exact hf pc h'.1
    rw [List.all_cons, this, bonusN_sound h0 hf h'.2]; rfl

def anyR {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec false (fun a _ ih => bite (f a) true ih) l

theorem anyR_eq {α : Type} (f : α → Bool) : ∀ l : List α, anyR f l = l.any f
  | [] => rfl
  | a :: l => by
    show bite (f a) true (anyR f l) = _
    rw [anyR_eq f l, List.any_cons]; cases f a <;> rfl

/-! ## Vertices -/

/-- `vI` on fractions. -/
def vIF (b q r : F) (np : NPF) : F :=
  (((np.d.add (np.w.mulN 2)).sub (np.w.mul r)).add ((np.qh.mulN 2).mul q)).add (np.vB.mul b)

theorem vIF_rep (b q r : ℚ) (x : NPF) (np : NP) (h : NPF.Rep x np) :
    F.Rep (vIF (ofQ b) (ofQ q) (ofQ r) x) (vI np b q r) :=
  ((((h.d.add (h.w.mulN 2)).sub (h.w.mul (rep_ofQ r))).add
    ((h.qh.mulN 2).mul (rep_ofQ q))).add (h.vB.mul (rep_ofQ b))).of_eq
    (by unfold vI; push_cast; ring)

/-- Loop over the cells of the record and of a vertex certificate. -/
def vcellsN (mkI : NPF → F) (vs : List VCell) : List Cell → ℕ → LnF → Bool :=
  List.rec (motive := fun _ => List Cell → ℕ → LnF → Bool) (fun cs _ _ => isNilR cs)
    (fun vc _ ih cs k L => List.rec false (fun c cs' _ =>
      let l := ofQ vc.c.l
      let h := ofQ vc.c.h
      let α := ofQ c.α
      let β := ofQ vc.c.β
      (ofQ c.l).eq l &&& (ofQ c.h).eq h &&& (ofQ c.r).eq (ofQ vc.c.r) &&& (ofQ c.β).eq β &&&
      (ofQ vc.alo).le α &&& α.le (ofQ vc.c.α) &&&
      bite (Nat.beq vc.k k) (lineOK L l h α β &&& ih cs' k L)
        (let L' := lineN mkI vc.k
         lineOK L' l h α β &&& ih cs' vc.k L')) cs) vs

theorem vcellsN_sound {pt : ℚ × ℚ × ℚ × Bool} {mkI : NPF → F}
    (hI : ∀ x np, NPF.Rep x np → F.Rep (mkI x) (vI np pt.1 pt.2.1 pt.2.2.1)) :
    ∀ (vs : List VCell) (cs : List Cell) (k : ℕ) (L : LnF),
      L.Good (fun np => vI np pt.1 pt.2.1 pt.2.2.1) k → vcellsN mkI vs cs k L = true →
      shapeEq cs (vs.map VCell.c) = true ∧
        (vs.zip cs).all (fun p => vcellOK pt p.1 p.2) = true
  | [], cs, k, L, _, h => by rw [isNilR_iff.1 h]; exact ⟨rfl, rfl⟩
  | vc :: vs, [], k, L, _, h => by simp [vcellsN] at h
  | vc :: vs, c :: cs, k, L, hL, h => by
    have h' : ((ofQ c.l).eq (ofQ vc.c.l) &&& (ofQ c.h).eq (ofQ vc.c.h) &&&
        (ofQ c.r).eq (ofQ vc.c.r) &&& (ofQ c.β).eq (ofQ vc.c.β) &&&
        (ofQ vc.alo).le (ofQ c.α) &&& (ofQ c.α).le (ofQ vc.c.α) &&&
        bite (Nat.beq vc.k k)
          (lineOK L (ofQ vc.c.l) (ofQ vc.c.h) (ofQ c.α) (ofQ vc.c.β) &&& vcellsN mkI vs cs k L)
          (lineOK (lineN mkI vc.k) (ofQ vc.c.l) (ofQ vc.c.h) (ofQ c.α) (ofQ vc.c.β) &&&
            vcellsN mkI vs cs vc.k (lineN mkI vc.k))) = true := h
    simp only [cand_eq_true, (rep_ofQ _).eq_iff (rep_ofQ _), (rep_ofQ _).le_iff (rep_ofQ _)] at h'
    obtain ⟨e1, e2, e3, e4, e5, e6, h'⟩ := h'
    have fin : ∀ (k' : ℕ) (L' : LnF), L'.Good (fun np => vI np pt.1 pt.2.1 pt.2.2.1) k' →
        vc.k = k' → lineOK L' (ofQ vc.c.l) (ofQ vc.c.h) (ofQ c.α) (ofQ vc.c.β) = true →
        vcellsN mkI vs cs k' L' = true →
        shapeEq (c :: cs) ((vc :: vs).map VCell.c) = true ∧
          ((vc :: vs).zip (c :: cs)).all (fun p => vcellOK pt p.1 p.2) = true := by
      intro k' L' hL' hk' hl hr
      obtain ⟨i1, i2⟩ := vcellsN_sound hI vs cs k' L' hL' hr
      simp only [lineOK, cand_eq_true] at hl
      obtain ⟨g1, g2, g3⟩ := hl
      obtain ⟨q, hq, hw, ht, rI, rs⟩ := hL' g1
      have rl := rep_ofQ vc.c.l
      have rh := rep_ofQ vc.c.h
      have ra := rep_ofQ c.α
      have rb := rep_ofQ vc.c.β
      rw [(rI.add (rs.mul rl)).le_iff (ra.add (rb.mul rl))] at g2
      rw [(rI.add (rs.mul rh)).le_iff (ra.add (rb.mul rh))] at g3
      have hv : vcellOK pt vc c = true := by
        simp only [vcellOK, hk', hq, hw, ht, g2, g3, e5, e6, decide_true, Bool.and_self]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, shapeEq, e1, e2, e3, e4, i1, and_self, decide_true, Bool.and_self]
      · rw [List.zip_cons_cons, List.all_cons, i2, hv]; rfl
    cases hk : Nat.beq vc.k k with
    | true =>
      rw [hk, bite_true, cand_eq_true] at h'
      exact fin k L hL (Nat.eq_of_beq_eq_true hk) h'.1 h'.2
    | false =>
      rw [hk, bite_false, cand_eq_true] at h'
      exact fin _ _ (lineN_good hI _) rfl h'.1 h'.2

def dummyL : LnF := ⟨false, ⟨0, 0, 1⟩, ⟨0, 0, 1⟩⟩

theorem dummyL_good (I : NP → ℚ) (k : ℕ) : dummyL.Good I k := by intro h; simp [dummyL] at h

/-- A band carries the bonus of a piece. -/
def vbandB (side : Bool) (pc : Piece) (vb : VBand) : Bool :=
  let c := vb.coef side
  sameB (ofQ vb.b.lo) (ofQ vb.b.Tc) (ofQ c.1) (ofQ c.2.1) (ofQ c.2.2.1) (ofQ c.2.2.2) pc

def vertRestN (V : VRec) (pt : ℚ × ℚ × ℚ × Bool) (c : CertJ) : Bool :=
  (decide (c.g = 18351 / 200000) && decide (c.S0 = 48) && decide (c.u0 = U0q) &&
    decide (c.u1 = U1q) && decide (c.C = V.C)) &&&
  vcellsN (vIF (ofQ pt.1) (ofQ pt.2.1) (ofQ pt.2.2.1)) V.cells c.cells 0 dummyL &&&
  bonusN (fun pc => anyR (vbandB pt.2.2.2 pc) V.bands) c.pieces

theorem vertRest_of_nat {V : VRec} {pt : ℚ × ℚ × ℚ × Bool} {c : CertJ}
    (h : vertRestN V pt c = true) : vertRest V pt c = true := by
  simp only [vertRestN, cand_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, h1, h2⟩ := h
  obtain ⟨b1, b2⟩ := vcellsN_sound (pt := pt) (vIF_rep pt.1 pt.2.1 pt.2.2.1) V.cells c.cells 0 _
    (dummyL_good _ _) h1
  have b3 : c.pieces.all (vpieceOK V pt.2.2.2) = true := by
    refine bonusN_sound (fun pc hz => ?_) (fun pc hf => ?_) h2
    · rw [vpieceOK, hz]; rfl
    · rw [anyR_eq, List.any_eq_true] at hf
      obtain ⟨vb, hvb, hf⟩ := hf
      rw [vpieceOK, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨vb, hvb, decide_eq_true (sameB_iff.1 hf)⟩
  simp only [vertRest, a1, a2, a3, a4, a5, b1, b2, b3, Bool.and_self]

/-! ## Warm records -/


def recRestN (R : WRec) : Bool :=
  certHeadN R.cert &&&
  (decide (R.cert.g = 18351 / 200000) && decide (R.cert.S0 = 48) &&
    decide (R.cert.u0 = U0q) && decide (R.cert.u1 = U1q)) &&&
  tcellsN (boxF (ofQ R.rlo) (ofQ R.q0) (ofQ R.q1) (ofQ R.b0) (ofQ R.b1)) (tcellOK R)
    (fun l _ => bite R.weighted ((ofQ R.bc.L).le l) true) R.tcells R.cert.cells 0 dummyL &&&
  bite R.weighted (R.cert.pieces.all (pieceBonusOK R) && weightedOK R)
    (bonusN (fun _ => false) R.cert.pieces)

theorem cellsEq_refl : ∀ cs : List Cell, cellsEq cs cs = true
  | [] => rfl
  | c :: cs => by simp [cellsEq, cellEq, cellsEq_refl cs]

theorem recRest_of_nat {R : WRec} (h : recRestN R = true) : recRest R = true := by
  simp only [recRestN, cand_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, h2, h3⟩ := h
  obtain ⟨b1, b2⟩ := tcellsN_sound (I := boxI R) (ok := tcellOK R) (boxF_rep R) (fun _ h => h)
    (fun tc he hx ⟨q, hq, hw, ht, g2, g3⟩ => by
      have hL : (!R.weighted || decide (R.bc.L ≤ tc.c.l)) = true := by
        cases hw' : R.weighted with
        | false => rfl
        | true =>
          rw [hw', bite_true] at hx
          simpa using (((rep_ofQ _).le_iff (rep_ofQ _)).1 hx)
      simp only [tcellOK, hq, hw, ht, g2, g3, he, hL, decide_true, Bool.and_self,
        Bool.false_eq_true, ite_false])
    _ _ 0 _ (dummyL_good _ _) h2
  have b3 : cellsEq R.cert.cells (R.tcells.map TCell.c) = true := by rw [b1]; exact cellsEq_refl _
  have b4 : R.cert.pieces.all (pieceBonusOK R) = true ∧ (!R.weighted || weightedOK R) = true := by
    cases hw : R.weighted with
    | true =>
      rw [hw, bite_true, Bool.and_eq_true] at h3
      exact ⟨h3.1, by simp [h3.2]⟩
    | false =>
      rw [hw, bite_false] at h3
      refine ⟨bonusN_sound (fun pc hz => ?_) (fun pc hf => by simp at hf) h3, rfl⟩
      rw [pieceBonusOK, hw]; simpa using hz
  simp only [recRest, certHead_of_nat h1, a1, a2, a3, a4, b2, b3, b4.1, b4.2, Bool.and_self]

/-- A band carries the bonus of a piece. -/
def bandB (pc : Piece) (b : ABand) : Bool :=
  sameB (ofQ b.lo) (ofQ b.Tc) (ofQ b.ab.A0) (ofQ b.ab.A1) (ofQ b.ab.B0) (ofQ b.ab.B1) pc

/-- No cell crosses `L`, and some cell ends there if `s` is `false`. -/
def splitN (L : F) (ts : List TCell) (s : Bool) : Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun s => s)
    (fun tc _ ih s => bite ((ofQ tc.c.h).le L) (ih (bite s true ((ofQ tc.c.h).eq L)))
      (L.le (ofQ tc.c.l) &&& ih s)) ts s

theorem splitN_sound (L : ℚ) : ∀ (ts : List TCell) (s : Bool), splitN (ofQ L) ts s = true →
    ts.all (fun tc => decide (tc.c.h ≤ L) || decide (L ≤ tc.c.l)) = true ∧
      (s = true ∨ ts.any (fun tc => decide (tc.c.h = L)) = true)
  | [], s, h => ⟨rfl, Or.inl h⟩
  | tc :: ts, s, h => by
    have h' : bite ((ofQ tc.c.h).le (ofQ L))
        (splitN (ofQ L) ts (bite s true ((ofQ tc.c.h).eq (ofQ L))))
        ((ofQ L).le (ofQ tc.c.l) &&& splitN (ofQ L) ts s) = true := h
    cases hb : (ofQ tc.c.h).le (ofQ L) with
    | true =>
      rw [hb, bite_true] at h'
      have e := ((rep_ofQ _).le_iff (rep_ofQ _)).1 hb
      obtain ⟨i1, i2⟩ := splitN_sound L ts _ h'
      refine ⟨by rw [List.all_cons, i1, decide_eq_true e]; rfl, ?_⟩
      rcases i2 with i2 | i2
      · cases s with
        | true => exact Or.inl rfl
        | false =>
          rw [bite_false] at i2
          refine Or.inr ?_
          rw [List.any_cons, decide_eq_true (((rep_ofQ _).eq_iff (rep_ofQ _)).1 i2)]; rfl
      · exact Or.inr (by rw [List.any_cons, i2, Bool.or_true])
    | false =>
      rw [hb, bite_false, cand_eq_true] at h'
      have e := ((rep_ofQ _).le_iff (rep_ofQ _)).1 h'.1
      obtain ⟨i1, i2⟩ := splitN_sound L ts _ h'.2
      refine ⟨by rw [List.all_cons, i1, decide_eq_true e, Bool.or_true]; rfl, ?_⟩
      exact i2.imp id fun i2 => by rw [List.any_cons, i2, Bool.or_true]

def arecRestN (A : ARec) : Bool :=
  certHeadN A.cert &&&
  (decide (A.cert.g = 18351 / 200000) && decide (A.cert.S0 = 48) &&
    decide (A.cert.u0 = U0q) && decide (A.cert.u1 = U1q) && decide (0 < A.L)) &&&
  tcellsN (boxF (ofQ A.rlo) (ofQ A.q0) (ofQ A.q1) (ofQ A.b0) (ofQ A.b1))
    (fun tc => tcellOK A.base ⟨tc.c, tc.k, false⟩) (fun _ _ => true) A.tcells A.cert.cells 0 dummyL &&&
  bonusN (fun pc => anyR (bandB pc) A.bands) A.cert.pieces &&&
  splitN (ofQ A.L) A.tcells false

theorem arecRest_of_nat {A : ARec} (h : arecRestN A = true) : arecRest A = true := by
  simp only [arecRestN, cand_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, h2, h3, h4⟩ := h
  obtain ⟨b1, b2⟩ := tcellsN_sound (I := boxI A.base)
    (ok := fun tc => tcellOK A.base ⟨tc.c, tc.k, false⟩) (boxF_rep A.base) (fun _ h => h)
    (fun tc _ _ ⟨q, hq, hw, ht, g2, g3⟩ => by
      simp only [tcellOK, hq, hw, ht, g2, g3, decide_true, Bool.and_self, Bool.false_eq_true,
        ite_false]
      rfl)
    _ _ 0 _ (dummyL_good _ _) h2
  have b3 : cellsEq A.cert.cells (A.tcells.map TCell.c) = true := by rw [b1]; exact cellsEq_refl _
  have b4 : A.cert.pieces.all (apieceOK A) = true := by
    refine bonusN_sound (fun pc hz => ?_) (fun pc hf => ?_) h3
    · rw [apieceOK, hz]; rfl
    · rw [anyR_eq, List.any_eq_true] at hf
      obtain ⟨b, hb, hf⟩ := hf
      rw [apieceOK, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨b, hb, decide_eq_true (sameB_iff.1 hf)⟩
  obtain ⟨b5, b6⟩ := splitN_sound _ _ _ h4
  have b6 := b6.resolve_left (by simp)
  simp only [arecRest, certHead_of_nat h1, a1, a2, a3, a4, a5, b2, b3, b4, b5, b6, Bool.and_self]

end PoissonReserve.Paper1
