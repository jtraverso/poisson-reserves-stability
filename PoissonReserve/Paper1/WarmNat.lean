/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PoissonReserve.Paper1.NatFrac
public import PoissonReserve.Paper1.WarmChunkJ

/-!
# The cell and piece walks on natural-number fractions
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open F

/-! ## Lists by raw recursors -/

def hdQ (l : List ℚ) : ℚ := List.rec 0 (fun a _ _ => a) l
def tlR {α : Type} (l : List α) : List α := List.rec [] (fun _ t _ => t) l
def isNilR {α : Type} (l : List α) : Bool := List.rec true (fun _ _ _ => false) l
def isConsR {α : Type} (l : List α) : Bool := List.rec false (fun _ _ _ => true) l
def dropR {α : Type} (n : ℕ) (l : List α) : List α :=
  Nat.rec (motive := fun _ => List α → List α) (fun l => l) (fun _ ih l => ih (tlR l)) n l

/-! ## States -/

/-- The recorded state with its four integral coefficients as fractions. -/
structure StF where
  (k : ℕ) (i0 i1 i2 i3 a b neg mom : F)

/-- The list has exactly four entries. -/
def len4 (l : List ℚ) : Bool :=
  let l1 := tlR l
  let l2 := tlR l1
  let l3 := tlR l2
  isConsR l3 &&& isNilR (tlR l3)

def St.toF (σ : St) : StF :=
  let l1 := tlR σ.I
  let l2 := tlR l1
  ⟨σ.k, ofQ (hdQ σ.I), ofQ (hdQ l1), ofQ (hdQ l2), ofQ (hdQ (tlR l2)), ofQ σ.inter, ofQ σ.slope,
    ofQ σ.neg, ofQ σ.mom⟩

/-- Push one hinge `(c, lo)`. -/
def StF.push (σ : StF) (c lo : F) : StF :=
  let m1 := c.mul lo
  let m2 := m1.mul lo
  ⟨Nat.succ σ.k, σ.i0.sub ((m2.mul lo).divN 6), σ.i1.add (m2.divN 2), σ.i2.sub (m1.divN 2),
    σ.i3.add (c.divN 6), σ.a.sub m1, σ.b.add c,
    bite (Nat.beq c.n 0) σ.neg (σ.neg.sub c), bite (Nat.beq c.n 0) σ.mom (σ.mom.sub m1)⟩

def StF.eqb (σ τ : StF) : Bool :=
  Nat.beq σ.k τ.k &&& σ.i0.eq τ.i0 &&& σ.i1.eq τ.i1 &&& σ.i2.eq τ.i2 &&& σ.i3.eq τ.i3 &&&
    σ.a.eq τ.a &&& σ.b.eq τ.b &&& σ.neg.eq τ.neg &&& σ.mom.eq τ.mom

/-- Push the next `n` hinges of `Q`, all at positions at most `x`, and go on with `k`. -/
def pushK (x : F) (n : ℕ) (σ : StF) (Q : List (ℚ × ℚ)) (k : StF → List (ℚ × ℚ) → Bool) : Bool :=
  Nat.rec (motive := fun _ => StF → List (ℚ × ℚ) → Bool) (fun σ Q => k σ Q)
    (fun _ ih σ Q => List.rec false (fun p Q' _ =>
      (ofQ p.2).le x &&& ih (σ.push (ofQ p.1) (ofQ p.2)) Q') Q) n σ Q

/-- The next state is reached by pushing hinges; go on with the hinges left. -/
def stepK (x : F) (σ σ' : St) (Q : List (ℚ × ℚ)) (k : List (ℚ × ℚ) → Bool) : Bool :=
  Nat.ble σ.k σ'.k &&& len4 σ'.I &&&
    pushK x (Nat.sub σ'.k σ.k) σ.toF Q (fun τ Q' => τ.eqb σ'.toF &&& k Q')

def headGeF (Q : List (ℚ × ℚ)) (y : F) : Bool :=
  List.rec true (fun p _ _ => y.le (ofQ p.2)) Q

/-! ## The Bernstein test of a cubic -/

/-- Weights of the ends of an interval in the Bernstein form of a cubic, over the denominator
`e = l.d * h.d`. -/
structure Wt where
  (e e2 e3 L1 U1 L U L2 U2 M L3 U3 LM UM : ℕ)

def mkWt (l h : F) : Wt :=
  let e := Nat.mul l.d h.d
  let L := Nat.mul l.p h.d
  let U := Nat.mul h.p l.d
  let e2 := Nat.mul e e
  let L2 := Nat.mul L L
  let U2 := Nat.mul U U
  let M := Nat.mul L U
  ⟨e, e2, Nat.mul e2 e, L, U, Nat.mul L e2, Nat.mul U e2, Nat.mul L2 e, Nat.mul U2 e,
    Nat.mul 2 (Nat.mul M e), Nat.mul L2 L, Nat.mul U2 U, Nat.mul 3 (Nat.mul L2 U),
    Nat.mul 3 (Nat.mul L U2)⟩

/-- The four Bernstein sums of one sign. -/
def dot0 (w : Wt) (c0 c1 c2 c3 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul c0 w.e3) (Nat.mul c1 w.L)) (Nat.add (Nat.mul c2 w.L2) (Nat.mul c3 w.L3))
def dot3 (w : Wt) (c0 c1 c2 c3 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul c0 w.e3) (Nat.mul c1 w.U)) (Nat.add (Nat.mul c2 w.U2) (Nat.mul c3 w.U3))
def dot1 (w : Wt) (c0 c1 c2 c3 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul c0 (Nat.mul 3 w.e3)) (Nat.mul c1 (Nat.add (Nat.mul 2 w.L) w.U)))
    (Nat.add (Nat.mul c2 (Nat.add w.L2 w.M)) (Nat.mul c3 w.LM))
def dot2 (w : Wt) (c0 c1 c2 c3 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul c0 (Nat.mul 3 w.e3)) (Nat.mul c1 (Nat.add w.L (Nat.mul 2 w.U))))
    (Nat.add (Nat.mul c2 (Nat.add w.U2 w.M)) (Nat.mul c3 w.UM))

/-- All four Bernstein coefficients are nonnegative (`p` the positive, `n` the negative parts). -/
def bern3N (w : Wt) (p0 p1 p2 p3 n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.ble (dot0 w n0 n1 n2 n3) (dot0 w p0 p1 p2 p3) &&&
  Nat.ble (dot1 w n0 n1 n2 n3) (dot1 w p0 p1 p2 p3) &&&
  Nat.ble (dot2 w n0 n1 n2 n3) (dot2 w p0 p1 p2 p3) &&&
  Nat.ble (dot3 w n0 n1 n2 n3) (dot3 w p0 p1 p2 p3)

/-- Bisection with integer coefficients cleared once, outside the recursion. -/
def cert3N (f : ℕ) (p0 p1 p2 p3 n0 n1 n2 n3 : ℕ) (l h : F) : Bool :=
  Nat.rec (motive := fun _ => F → F → Bool)
    (fun l h => bern3N (mkWt l h) p0 p1 p2 p3 n0 n1 n2 n3)
    (fun _ ih l h => bite (bern3N (mkWt l h) p0 p1 p2 p3 n0 n1 n2 n3) true
      (let m := (l.add h).divN 2
       ih l m &&& ih m h)) f l h

def cert3 (f : ℕ) (c0 c1 c2 c3 : F) (l h : F) : Bool :=
  let d01 := Nat.mul c0.d c1.d
  let d23 := Nat.mul c2.d c3.d
  let e0 := Nat.mul c1.d d23
  let e1 := Nat.mul c0.d d23
  let e2 := Nat.mul c3.d d01
  let e3 := Nat.mul c2.d d01
  cert3N f (Nat.mul c0.p e0) (Nat.mul c1.p e1) (Nat.mul c2.p e2) (Nat.mul c3.p e3)
    (Nat.mul c0.n e0) (Nat.mul c1.n e1) (Nat.mul c2.n e2) (Nat.mul c3.n e3) l h

/-! ## The Bernstein test of a quartic -/

/-- The five Bernstein sums of one sign for a quartic; `c0, …, c3` already carry one factor `e`. -/
def quad0 (w : Wt) (c0 c1 c2 c3 c4 : ℕ) : ℕ := Nat.add (dot0 w c0 c1 c2 c3) (Nat.mul c4 (Nat.mul w.L3 w.L1))
def quad4 (w : Wt) (c0 c1 c2 c3 c4 : ℕ) : ℕ := Nat.add (dot3 w c0 c1 c2 c3) (Nat.mul c4 (Nat.mul w.U3 w.U1))
def quad1 (w : Wt) (c0 c1 c2 c3 c4 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.mul c0 (Nat.mul 4 w.e3)) (Nat.mul c1 (Nat.add (Nat.mul 3 w.L) w.U)))
    (Nat.add (Nat.mul c2 (Nat.add (Nat.mul 2 w.L2) w.M)) (Nat.mul c3 (Nat.add w.L3 w.LM))))
    (Nat.mul c4 (Nat.mul 4 (Nat.mul w.L3 w.U1)))
def quad2 (w : Wt) (c0 c1 c2 c3 c4 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.mul c0 (Nat.mul 6 w.e3)) (Nat.mul c1 (Nat.mul 3 (Nat.add w.L w.U))))
    (Nat.add (Nat.mul c2 (Nat.add (Nat.add w.L2 w.U2) (Nat.mul 2 w.M))) (Nat.mul c3 (Nat.add w.LM w.UM))))
    (Nat.mul c4 (Nat.mul 2 (Nat.mul w.LM w.U1)))
def quad3 (w : Wt) (c0 c1 c2 c3 c4 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.mul c0 (Nat.mul 4 w.e3)) (Nat.mul c1 (Nat.add w.L (Nat.mul 3 w.U))))
    (Nat.add (Nat.mul c2 (Nat.add w.M (Nat.mul 2 w.U2))) (Nat.mul c3 (Nat.add w.UM w.U3))))
    (Nat.mul c4 (Nat.mul 4 (Nat.mul w.U3 w.L1)))

def bern4N (w : Wt) (p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 : ℕ) : Bool :=
  Nat.ble (quad0 w (Nat.mul n0 w.e) (Nat.mul n1 w.e) (Nat.mul n2 w.e) (Nat.mul n3 w.e) n4)
    (quad0 w (Nat.mul p0 w.e) (Nat.mul p1 w.e) (Nat.mul p2 w.e) (Nat.mul p3 w.e) p4) &&&
  Nat.ble (quad1 w (Nat.mul n0 w.e) (Nat.mul n1 w.e) (Nat.mul n2 w.e) (Nat.mul n3 w.e) n4)
    (quad1 w (Nat.mul p0 w.e) (Nat.mul p1 w.e) (Nat.mul p2 w.e) (Nat.mul p3 w.e) p4) &&&
  Nat.ble (quad2 w (Nat.mul n0 w.e) (Nat.mul n1 w.e) (Nat.mul n2 w.e) (Nat.mul n3 w.e) n4)
    (quad2 w (Nat.mul p0 w.e) (Nat.mul p1 w.e) (Nat.mul p2 w.e) (Nat.mul p3 w.e) p4) &&&
  Nat.ble (quad3 w (Nat.mul n0 w.e) (Nat.mul n1 w.e) (Nat.mul n2 w.e) (Nat.mul n3 w.e) n4)
    (quad3 w (Nat.mul p0 w.e) (Nat.mul p1 w.e) (Nat.mul p2 w.e) (Nat.mul p3 w.e) p4) &&&
  Nat.ble (quad4 w (Nat.mul n0 w.e) (Nat.mul n1 w.e) (Nat.mul n2 w.e) (Nat.mul n3 w.e) n4)
    (quad4 w (Nat.mul p0 w.e) (Nat.mul p1 w.e) (Nat.mul p2 w.e) (Nat.mul p3 w.e) p4)

def cert4N (f : ℕ) (p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 : ℕ) (l h : F) : Bool :=
  Nat.rec (motive := fun _ => F → F → Bool)
    (fun l h => bern4N (mkWt l h) p0 p1 p2 p3 p4 n0 n1 n2 n3 n4)
    (fun _ ih l h => bite (bern4N (mkWt l h) p0 p1 p2 p3 p4 n0 n1 n2 n3 n4) true
      (let m := (l.add h).divN 2
       ih l m &&& ih m h)) f l h

def cert4 (f : ℕ) (c0 c1 c2 c3 c4 : F) (l h : F) : Bool :=
  let d01 := Nat.mul c0.d c1.d
  let d23 := Nat.mul c2.d c3.d
  let d234 := Nat.mul d23 c4.d
  let d014 := Nat.mul d01 c4.d
  let e0 := Nat.mul c1.d d234
  let e1 := Nat.mul c0.d d234
  let e2 := Nat.mul c3.d d014
  let e3 := Nat.mul c2.d d014
  let e4 := Nat.mul d01 d23
  cert4N f (Nat.mul c0.p e0) (Nat.mul c1.p e1) (Nat.mul c2.p e2) (Nat.mul c3.p e3)
    (Nat.mul c4.p e4) (Nat.mul c0.n e0) (Nat.mul c1.n e1) (Nat.mul c2.n e2) (Nat.mul c3.n e3)
    (Nat.mul c4.n e4) l h

/-! ## Pieces -/

/-- Profile constants as fractions. -/
structure PrF where
  (A2 err u u2 k0 k1 k2 k3 k4 k5 : F)

def mkPrF (pr : Prof) : PrF :=
  let A := ofQ pr.A
  let err := ofQ pr.err
  let C := ofQ pr.C
  let u0 := ofQ pr.u0
  let u1 := ofQ pr.u1
  let u := ofQ pr.u
  let u2 := u.mul u
  let cu2 := C.mul u2
  ⟨A.divN 2, err, u, u2, ((u2.mul A).divN 6).sub ((cu2.mul u).mul u0),
    (((u.mul A).divN 2).sub ((u2.mul err).divN 2)).sub (cu2.mul (u0.add (u.mul u1))),
    ((u.mul err).divN 2).add (cu2.mul u1), err.add ((C.mul u0).mulN 2), (C.mul u1).mulN 2,
    (A.divN 2).add (A.divN 6)⟩

/-- The pieces of the profile test that do not depend on the piece. -/
def prOK (pr : Prof) : Bool :=
  (ofQ pr.err).nonneg &&& (ofQ pr.C).nonneg &&& (ofQ pr.u0).nonneg &&& (ofQ pr.u1).nonneg &&&
    (ofQ pr.u).pos

/-- One piece on the state `σ`, with the remaining hinges `Q`. The integral has coefficients
`c0, c1, c2, σ.i3`; the tail polynomial at `x = u` is built on `t0, t1, t2, σ.i3`; `J` bounds the
jumps. A piece that ends before `u` tests the tail at `x = t`, built on `v0, v1, v2, σ.i3`; `slow`
is the original test, used for a piece with `u` inside. -/
def pieceN (f : ℕ) (P : PrF) (slow : Bool) (σ : StF) (Q : List (ℚ × ℚ)) (k : ℕ)
    (l h A0 A1 B0 B1 J c0 c1 c2 t0 t1 t2 v1 v2 : F) : Bool :=
  Nat.beq σ.k k &&& headGeF Q h &&& l.lt h &&& l.nonneg &&& h.le ⟨2, 0, 1⟩ &&& B1.nonneg &&&
  (B0.add J).le P.A2 &&&
  bite (P.u.le l)
    (cert3 f (c0.sub A1) (c1.add A0) c2 σ.i3 l h &&&
    cert3 f
      (((t0.add P.k0).add ((P.u.mul B1).sub A1)).add
        (P.u2.mul (((σ.mom.divN 8).sub (σ.a.divN 6)).sub ((P.u.mul σ.neg).divN 24))))
      (((t1.add P.k1).add (A0.sub (P.u.mul B0))).sub
        (P.u2.mul ((σ.b.divN 6).add (σ.neg.divN 8))))
      (t2.sub P.k2) σ.i3 l h)
    (bite (h.le P.u)
      (cert3 f (c0.sub A1) (c1.add A0) c2 σ.i3 l h &&&
      cert4 f (c0.sub A1) (v1.add (A0.add B1))
        (((v2.add P.k5).sub B0).add ((σ.mom.divN 8).sub (σ.a.divN 6)))
        (σ.i3.sub (P.k3.add ((σ.b.add σ.neg).divN 6))) P.k4.neg l h)
      slow)

/-! ## Cells -/

/-- Constants of the cell test: `g`, `1 / S₀`, `g / (1 - 3 g)`, `err`. -/
structure CeF where
  (g s0 g3 err : F)

def mkCeF (g S0 err : ℚ) : CeF :=
  let gg := ofQ g
  ⟨gg, F.divP ⟨1, 0, 1⟩ (ofQ S0), F.divP gg (F.sub ⟨1, 0, 1⟩ (gg.mulN 3)), ofQ err⟩

/-- The constants are in range. -/
def ceOK (g S0 : ℚ) : Bool :=
  (ofQ g).nonneg &&& (F.sub ⟨1, 0, 1⟩ ((ofQ g).mulN 3)).pos &&& (ofQ S0).pos

/-- One end `z` of a cell: `w = 1 - g z`, `K = α + β z`, `y` the profile. -/
def endN (C : CeF) (r2 rr w K y : F) : Bool :=
  w.pos &&& K.pos &&& (y.add (C.g.divP w)).le ((r2.sub K).divP rr) &&& (y.neg.mul C.g3).le C.err

/-- One cell with profile `a + b z`. -/
def cellN (C : CeF) (Q : List (ℚ × ℚ)) (a b s l h r α β : F) : Bool :=
  let K := α.add (β.mul l)
  let K' := α.add (β.mul h)
  let r2 := r.mulN 2
  let rr := r.mul r
  headGeF Q h &&& r.pos &&& l.lt h &&& C.s0.lt K &&&
  bite (C.s0.lt K') true (h.eq ⟨2, 0, 1⟩ &&& (α.add (β.mulN 2)).nonneg &&& (β.mulN 2).lt ⟨0, 1, 1⟩) &&&
  endN C r2 rr (F.sub ⟨1, 0, 1⟩ (C.g.mul s)) K (a.add (b.mul l)) &&&
  endN C r2 rr (F.sub ⟨1, 0, 1⟩ (C.g.mul h)) K' (a.add (b.mul h))

/-! ## Jumps -/

/-- The jumps up to `z`. -/
def shiftF (z : F) (js : List (ℚ × ℚ)) : F :=
  List.rec ⟨0, 0, 1⟩ (fun p _ ih => bite ((ofQ p.1).le z) ((ofQ p.2).add ih) ih) js

def noJumpF (l h : F) (js : List (ℚ × ℚ)) : Bool :=
  List.rec true (fun p _ ih => bite ((ofQ p.1).le l) true (h.le (ofQ p.1)) &&& ih) js

/-- Absolute value. -/
def F.absF (x : F) : F := bite (Nat.ble x.n x.p) x x.neg

/-- Sum over the passed jumps `(v, J)` of `g v J`. -/
def sumJ (g : F → F → F) (z : F) (js : List (ℚ × ℚ)) : F :=
  List.rec ⟨0, 0, 1⟩ (fun p _ ih => bite ((ofQ p.1).le z) ((g (ofQ p.1) (ofQ p.2)).add ih) ih) js

/-- Sum of the absolute values of all jumps. -/
def absSum (js : List (ℚ × ℚ)) : F :=
  List.rec ⟨0, 0, 1⟩ (fun p _ ih => (ofQ p.2).absF.add ih) js

def jposOK (js : List (ℚ × ℚ)) : Bool :=
  List.rec true (fun p _ ih => (ofQ p.1).nonneg &&& ih) js

/-! ## Walks -/

section walks
variable {α : Type} (S : St → List (ℚ × ℚ) → ℚ → St → α → (List (ℚ × ℚ) → Bool) → Bool)
  (hi : α → ℚ)

/-- `n` steps from the state `σ` at `s`, with the remaining hinges `Q`. -/
def runN (n : ℕ) (σ : St) (Q : List (ℚ × ℚ)) (s : ℚ) (ss : List St) (cs : List α) : Bool :=
  Nat.rec (motive := fun _ => St → List (ℚ × ℚ) → ℚ → List St → List α → Bool)
    (fun _ _ _ _ _ => true)
    (fun _ ih σ Q s ss cs => List.rec false (fun σ' ss' _ => List.rec false (fun c cs' _ =>
      S σ Q s σ' c (fun Q' => ih σ' Q' (hi c) ss' cs')) cs) ss) n σ Q s ss cs

/-- All the steps left; the last one ends at `2` and satisfies `lastOK`. -/
def endR (lastOK : List (ℚ × ℚ) → Bool) (cs : List α) (σ : St) (Q : List (ℚ × ℚ)) (s : ℚ)
    (ss : List St) : Bool :=
  List.rec (motive := fun _ => St → List (ℚ × ℚ) → ℚ → List St → Bool)
    (fun _ _ _ _ => false)
    (fun c cs' ih σ Q s ss => List.rec false (fun σ' ss' _ =>
      S σ Q s σ' c (fun Q' => bite (isNilR cs')
        (isNilR ss' &&& lastOK Q' &&& (ofQ (hi c)).eq ⟨2, 0, 1⟩) (ih σ' Q' (hi c) ss'))) ss) cs
    σ Q s ss

/-- Call `k` with the hinges after the first `n`, of which there are at least `n`. -/
def dropK (n : ℕ) (hs : List (ℚ × ℚ)) (k : List (ℚ × ℚ) → Bool) : Bool :=
  Nat.rec (k hs) (fun j _ => List.rec false (fun _ Q _ => k Q) (dropR j hs)) n

/-- Start `m` steps after `(σ, 0)`: call `k` with the state, the hinges left, the position and the
remaining lists. -/
def startN (hs : List (ℚ × ℚ)) (m : ℕ) (σ : St) (ss : List St) (cs : List α)
    (k : St → List (ℚ × ℚ) → ℚ → List St → List α → Bool) : Bool :=
  let go := fun σ s ss cs => len4 σ.I &&& dropK σ.k hs (fun Q => k σ Q s ss cs)
  Nat.rec (go σ 0 ss cs) (fun m' _ =>
    List.rec false (fun σ' ss' _ => List.rec false (fun c cs' _ => go σ' (hi c) ss' cs')
      (dropR m' cs)) (dropR m' ss)) m

end walks

/-- The step of the walk over pieces. -/
def pieceS (f : ℕ) (pr : Prof) (P : PrF) (σ : St) (Q : List (ℚ × ℚ)) (s : ℚ) (σ' : St) (pc : Piece)
    (k : List (ℚ × ℚ) → Bool) : Bool :=
  let l := ofQ pc.l
  let τ := σ'.toF
  l.eq (ofQ s) &&& stepK l σ σ' Q (fun Q' =>
    pieceN f P (pieceFast f pr (σ'.agg pr.hs) pc) τ Q' pc.k l (ofQ pc.h) (ofQ pc.A0) (ofQ pc.A1)
      (ofQ pc.B0) (ofQ pc.B1) P.err τ.i0 τ.i1 τ.i2 τ.i0 τ.i1 τ.i2 τ.i1 τ.i2 &&& k Q')

/-- The step of the walk over pieces with jumps. -/
def pieceSJ (f : ℕ) (pr : Prof) (js : List (ℚ × ℚ)) (P : PrF) (σ : St) (Q : List (ℚ × ℚ)) (s : ℚ)
    (σ' : St) (pc : Piece) (k : List (ℚ × ℚ) → Bool) : Bool :=
  let l := ofQ pc.l
  let h := ofQ pc.h
  let τ := σ'.toF
  let c0 := τ.i0.add ((sumJ (fun v J => (J.mul v).mul v) l js).divN 2)
  let c1 := τ.i1.sub (sumJ (fun v J => J.mul v) l js)
  let c2 := τ.i2.add ((sumJ (fun _ J => J) l js).divN 2)
  let D0 := (sumJ (fun v J => J.absF.mul v) l js).divN 2
  let D1 := (sumJ (fun _ J => J.absF) l js).divN 2
  l.eq (ofQ s) &&& stepK l σ σ' Q (fun Q' => noJumpF l h js &&&
    pieceN f P (pieceFastJ f pr js (σ'.agg pr.hs) pc) τ Q' pc.k l h (ofQ pc.A0) (ofQ pc.A1)
      (ofQ pc.B0) (ofQ pc.B1) (P.err.add ((absSum js).divN 2)) c0 c1 c2
      (c0.add (P.u.mul D0)) (c1.sub (P.u.mul D1)) c2 (c1.add D0) (c2.sub D1) &&& k Q')

/-- The step of the walk over cells. -/
def cellS (C : CeF) (σ : St) (Q : List (ℚ × ℚ)) (s : ℚ) (σ' : St) (c : Cell)
    (k : List (ℚ × ℚ) → Bool) : Bool :=
  let l := ofQ c.l
  l.eq (ofQ s) &&& stepK l σ σ' Q (fun Q' =>
    cellN C Q' (ofQ σ'.inter) (ofQ σ'.slope) (ofQ s) l (ofQ c.h) (ofQ c.r) (ofQ c.α) (ofQ c.β) &&& k Q')

/-- The step of the walk over cells with jumps. -/
def cellSJ (C : CeF) (js : List (ℚ × ℚ)) (σ : St) (Q : List (ℚ × ℚ)) (s : ℚ) (σ' : St) (c : Cell)
    (k : List (ℚ × ℚ) → Bool) : Bool :=
  let l := ofQ c.l
  let h := ofQ c.h
  l.eq (ofQ s) &&& stepK l σ σ' Q (fun Q' => noJumpF l h js &&&
    cellN C Q' ((ofQ σ'.inter).add (shiftF l js)) (ofQ σ'.slope) (ofQ s) l h (ofQ c.r) (ofQ c.α)
      (ofQ c.β) &&& k Q')

/-! ## Chunks -/

def cellChunkN (c : Cert) (ss : List St) (n k : ℕ) : Bool :=
  ceOK c.g c.S0 &&& startN Cell.h c.hs (Nat.mul k n) (St.init c.A c.B) ss c.cells
    (runN (cellS (mkCeF c.g c.S0 c.err)) Cell.h n)

def cellRestN (c : Cert) (ss : List St) (n k : ℕ) : Bool :=
  ceOK c.g c.S0 &&& startN Cell.h c.hs (Nat.mul k n) (St.init c.A c.B) ss c.cells
    (fun σ Q s ss cs => endR (cellS (mkCeF c.g c.S0 c.err)) Cell.h (fun _ => true) cs σ Q s ss)

def pieceChunkN (c : Cert) (ss : List St) (n k : ℕ) : Bool :=
  prOK c.prof &&& startN Piece.h c.hs (Nat.mul k n) (St.init c.A c.B) ss c.pieces
    (runN (pieceS c.fuel c.prof (mkPrF c.prof)) Piece.h n)

def cellChunkJN (c : CertJ) (ss : List St) (n k : ℕ) : Bool :=
  ceOK c.g c.S0 &&& startN Cell.h c.hs (Nat.mul k n) (St.init c.A c.B) ss c.cells
    (runN (cellSJ (mkCeF c.g c.S0 c.err) c.js) Cell.h n)

def cellRestJN (c : CertJ) (ss : List St) (n k : ℕ) : Bool :=
  ceOK c.g c.S0 &&& startN Cell.h c.hs (Nat.mul k n) (St.init c.A c.B) ss c.cells
    (fun σ Q s ss cs => endR (cellSJ (mkCeF c.g c.S0 c.err) c.js) Cell.h (fun _ => true) cs σ Q s ss)

def pieceChunkJN (c : CertJ) (ss : List St) (n k : ℕ) : Bool :=
  prOK c.prof &&& jposOK c.js &&&
    startN Piece.h c.hs (Nat.mul k n) (St.init c.A c.B) ss c.pieces
      (runN (pieceSJ c.fuel c.prof c.js (mkPrF c.prof)) Piece.h n)

def pieceRestJN (c : CertJ) (ss : List St) (n k : ℕ) : Bool :=
  prOK c.prof &&& jposOK c.js &&&
    startN Piece.h c.hs (Nat.mul k n) (St.init c.A c.B) ss c.pieces
      (fun σ Q s ss cs => endR (pieceSJ c.fuel c.prof c.js (mkPrF c.prof)) Piece.h isNilR cs σ Q s ss)

def pieceRestN (c : Cert) (ss : List St) (n k : ℕ) : Bool :=
  prOK c.prof &&& startN Piece.h c.hs (Nat.mul k n) (St.init c.A c.B) ss c.pieces
    (fun σ Q s ss cs => endR (pieceS c.fuel c.prof (mkPrF c.prof)) Piece.h isNilR cs σ Q s ss)

/-! ## Soundness -/

theorem tlR_eq {α : Type} (l : List α) : tlR l = l.tail := by cases l <;> rfl

theorem isNilR_iff {α : Type} {l : List α} : isNilR l = true ↔ l = [] := by
  cases l <;> simp [isNilR]

theorem isConsR_iff {α : Type} {l : List α} : isConsR l = true ↔ l ≠ [] := by
  cases l <;> simp [isConsR]

theorem dropR_eq {α : Type} : ∀ (n : ℕ) (l : List α), dropR n l = l.drop n
  | 0, l => rfl
  | n + 1, l => by
    show dropR n (tlR l) = _
    rw [dropR_eq n, tlR_eq, List.drop_tail]

theorem len4_spec {l : List ℚ} (h : len4 l = true) : ∃ a b c d, l = [a, b, c, d] := by
  simp only [len4, cand_eq_true, tlR_eq, isConsR_iff, isNilR_iff] at h
  match l, h with
  | [], h => simp at h
  | [_], h => simp at h
  | [_, _], h => simp at h
  | [_, _, _], h => simp at h
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _, h => simp at h

theorem F.Rep.of_eq {x : F} {a b : ℚ} (h : Rep x a) (e : a = b) : Rep x b := e ▸ h

theorem ofQ_n_zero {q : ℚ} : Nat.beq (ofQ q).n 0 = true ↔ 0 ≤ q := by
  rw [Nat.beq_eq, ← Rat.num_nonneg]
  simp only [ofQ]
  cases q.num with
  | ofNat n => simp [im]
  | negSucc n => simp [im]

/-- `x` represents the state `σ`. -/
structure StF.Rep (x : StF) (σ : St) : Prop where
  hk : x.k = σ.k
  hI : ∃ q0 q1 q2 q3, σ.I = [q0, q1, q2, q3] ∧ F.Rep x.i0 q0 ∧ F.Rep x.i1 q1 ∧ F.Rep x.i2 q2 ∧
    F.Rep x.i3 q3
  ha : F.Rep x.a σ.inter
  hb : F.Rep x.b σ.slope
  hn : F.Rep x.neg σ.neg
  hm : F.Rep x.mom σ.mom

theorem St.toF_rep {σ : St} (h : len4 σ.I = true) : σ.toF.Rep σ := by
  obtain ⟨a, b, c, d, hI⟩ := len4_spec h
  refine ⟨rfl, ⟨a, b, c, d, hI, ?_⟩, rep_ofQ _, rep_ofQ _, rep_ofQ _, rep_ofQ _⟩
  simp only [St.toF, hI]
  exact ⟨rep_ofQ _, rep_ofQ _, rep_ofQ _, rep_ofQ _⟩

theorem StF.push_rep {x : StF} {σ : St} (h : x.Rep σ) (p : ℚ × ℚ) :
    (x.push (ofQ p.1) (ofQ p.2)).Rep (σ.push p) := by
  obtain ⟨hk, ⟨q0, q1, q2, q3, hI, h0, h1, h2, h3⟩, ha, hb, hn, hm⟩ := h
  have hc := rep_ofQ p.1
  have hl := rep_ofQ p.2
  have m1 := hc.mul hl
  have m2 := m1.mul hl
  have m3 := m2.mul hl
  refine ⟨by simp [StF.push, St.push, hk], ⟨q0 + -p.1 * p.2 ^ 3 / 6, q1 + p.1 * p.2 ^ 2 / 2,
    q2 + -p.1 * p.2 / 2, q3 + p.1 / 6, by simp [St.push, hI, hingeCube, addP], ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · exact (h0.sub (m3.divN (k := 6) (by norm_num))).of_eq (by push_cast; ring)
  · exact (h1.add (m2.divN (k := 2) (by norm_num))).of_eq (by push_cast; ring)
  · exact (h2.sub (m1.divN (k := 2) (by norm_num))).of_eq (by push_cast; ring)
  · exact (h3.add (hc.divN (k := 6) (by norm_num))).of_eq (by push_cast; ring)
  · exact ha.sub m1
  · exact hb.add hc
  · simp only [StF.push, St.push]
    by_cases hp : 0 ≤ p.1
    · rw [ofQ_n_zero.2 hp, bite_true, if_neg (not_lt.2 hp)]; exact hn.of_eq (by ring)
    · rw [Bool.eq_false_iff.2 (fun e => hp (ofQ_n_zero.1 e)), bite_false, if_pos (not_le.1 hp)]
      exact (hn.sub hc).of_eq (by ring)
  · simp only [StF.push, St.push]
    by_cases hp : 0 ≤ p.1
    · rw [ofQ_n_zero.2 hp, bite_true, if_neg (not_lt.2 hp)]; exact hm.of_eq (by ring)
    · rw [Bool.eq_false_iff.2 (fun e => hp (ofQ_n_zero.1 e)), bite_false, if_pos (not_le.1 hp)]
      exact (hm.sub m1).of_eq (by ring)

theorem StF.eq_of_eqb {x y : StF} {σ τ : St} (hx : x.Rep σ) (hy : y.Rep τ)
    (h : x.eqb y = true) : σ = τ := by
  obtain ⟨hk, ⟨q0, q1, q2, q3, hI, h0, h1, h2, h3⟩, ha, hb, hn, hm⟩ := hx
  obtain ⟨hk', ⟨r0, r1, r2, r3, hI', h0', h1', h2', h3'⟩, ha', hb', hn', hm'⟩ := hy
  simp only [StF.eqb, cand_eq_true, h0.eq_iff h0', h1.eq_iff h1', h2.eq_iff h2', h3.eq_iff h3',
    ha.eq_iff ha', hb.eq_iff hb', hn.eq_iff hn', hm.eq_iff hm', Nat.beq_eq, hk, hk'] at h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h
  cases σ; cases τ
  simp only at hI hI' e1 e6 e7 e8 e9
  subst hI hI' e1 e2 e3 e4 e5 e6 e7 e8 e9
  rfl

theorem pushK_sound {x : F} {z : ℚ} (hx : F.Rep x z) {k : StF → List (ℚ × ℚ) → Bool} :
    ∀ (n : ℕ) (y : StF) (σ : St) (Q : List (ℚ × ℚ)), y.Rep σ → pushK x n y Q k = true →
      n ≤ Q.length ∧ (∀ p ∈ Q.take n, p.2 ≤ z) ∧
        ∃ y' : StF, y'.Rep (σ.pushList (Q.take n)) ∧ k y' (Q.drop n) = true
  | 0, y, σ, Q, hy, h => ⟨Nat.zero_le _, by simp, y, by simpa [St.pushList] using hy, h⟩
  | n + 1, y, σ, [], hy, h => by simp [pushK] at h
  | n + 1, y, σ, p :: Q, hy, h => by
    have h' : ((ofQ p.2).le x &&& pushK x n (y.push (ofQ p.1) (ofQ p.2)) Q k) = true := h
    rw [cand_eq_true, (rep_ofQ _).le_iff hx] at h'
    obtain ⟨h1, h2, h3⟩ := pushK_sound hx n _ (σ.push p) Q (StF.push_rep hy p) h'.2
    refine ⟨by simpa using h1, ?_, by simpa [St.pushList] using h3⟩
    intro q hq
    simp only [List.take_succ_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h'.1
    · exact h2 q hq

theorem stepK_sound {x : F} {z : ℚ} (hx : F.Rep x z) {hs : List (ℚ × ℚ)} {σ σ' : St}
    {k : List (ℚ × ℚ) → Bool} (hI : len4 σ.I = true) (hσ : σ.k ≤ hs.length)
    (h : stepK x σ σ' (hs.drop σ.k) k = true) :
    stepOK hs z σ σ' = true ∧ len4 σ'.I = true ∧ σ'.k ≤ hs.length ∧ k (hs.drop σ'.k) = true := by
  simp only [stepK, cand_eq_true, Nat.ble_eq] at h
  obtain ⟨hk, hI', h⟩ := h
  obtain ⟨h1, h2, y', hy', h3⟩ := pushK_sound hx _ _ σ _ (St.toF_rep hI) h
  rw [cand_eq_true] at h3
  have e := StF.eq_of_eqb hy' (St.toF_rep hI') h3.1
  simp only [Nat.sub_eq, List.length_drop, List.drop_drop] at h1 h2 h3 e
  have hle : σ'.k ≤ hs.length := by omega
  rw [Nat.add_sub_cancel' hk] at h3
  refine ⟨?_, hI', hle, h3.2⟩
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨hk, hle⟩, h2⟩, e⟩

theorem headGeF_sound {y : F} {z : ℚ} (hy : F.Rep y z) {Q : List (ℚ × ℚ)}
    (h : headGeF Q y = true) : headGe Q z = true := by
  cases Q with
  | nil => rfl
  | cons p Q => exact decide_eq_true ((hy.le_iff (rep_ofQ p.2)).1 h)

/-! ### The Bernstein test -/

/-- `x` represents `q` with no negative part. -/
def Rep0 (x : F) (q : ℚ) : Prop := F.Rep x q ∧ x.n = 0

theorem rep0_ofQ {q : ℚ} (h : 0 ≤ q) : Rep0 (ofQ q) q :=
  ⟨rep_ofQ q, Nat.eq_of_beq_eq_true (ofQ_n_zero.2 h)⟩

theorem Rep0.mid {x y : F} {a b : ℚ} (hx : Rep0 x a) (hy : Rep0 y b) :
    Rep0 ((x.add y).divN 2) ((a + b) / 2) :=
  ⟨((hx.1.add hy.1).divN (k := 2) (by norm_num)).of_eq (by norm_num), by
    simp [F.add, F.divN, hx.2, hy.2]⟩

theorem Rep0.val {x : F} {a : ℚ} (h : Rep0 x a) : (x.p : ℚ) = a * x.d := by
  have := h.1.2; rw [h.2] at this; simpa using this

/-- The homogeneous form of `homZ` before clearing denominators. -/
def homQ (l h : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => addP (scaleP a (binomRow p.length))
      (addP (scaleP l (homQ l h p) ++ [0]) (0 :: scaleP h (homQ l h p)))

def castL (p : List ℤ) : List ℚ := List.map (fun z : ℤ => (z : ℚ)) p

theorem castL_add : ∀ p q, castL (IntegerBernstein.addZ p q) = addP (castL p) (castL q)
  | [], _ => by simp [IntegerBernstein.addZ, castL, addP]
  | _ :: _, [] => by simp [IntegerBernstein.addZ, castL, addP]
  | a :: p, b :: q => by
    have ih := castL_add p q
    simp only [castL, IntegerBernstein.addZ, addP, List.map_cons, Int.cast_add] at ih ⊢
    rw [ih]

theorem castL_scale (c : ℤ) (p : List ℤ) :
    castL (IntegerBernstein.scaleZ c p) = scaleP (c : ℚ) (castL p) := by
  simp [IntegerBernstein.scaleZ, scaleP, castL, List.map_map, Function.comp_def]

theorem castL_binom : ∀ n, castL (IntegerBernstein.binomZ n) = binomRow n
  | 0 => by simp [castL, IntegerBernstein.binomZ, binomRow]
  | n + 1 => by
    simp only [IntegerBernstein.binomZ, castL_add, binomRow]
    have ih := castL_binom n
    simp only [castL, List.map_cons, List.map_append, List.map_nil, Int.cast_zero] at ih ⊢
    rw [ih]

theorem scaleP_addP (c : ℚ) : ∀ p q, scaleP c (addP p q) = addP (scaleP c p) (scaleP c q)
  | [], _ => by simp [scaleP, addP]
  | _ :: _, [] => by simp [scaleP, addP]
  | a :: p, b :: q => by
    have ih := scaleP_addP c p q
    simp only [scaleP, addP, List.map_cons] at ih ⊢
    rw [ih, mul_add]

theorem scaleP_scaleP (c d : ℚ) (p : List ℚ) : scaleP c (scaleP d p) = scaleP (c * d) p := by
  simp [scaleP, List.map_map, Function.comp_def, mul_assoc]

theorem scaleP_snoc (c : ℚ) (p : List ℚ) : scaleP c (p ++ [0]) = scaleP c p ++ [0] := by
  simp [scaleP]

theorem scaleP_cons0 (c : ℚ) (p : List ℚ) : scaleP c (0 :: p) = 0 :: scaleP c p := by
  simp [scaleP]

theorem castL_homZ (l h : ℚ) : ∀ p, 0 < (IntegerBernstein.homZ l h p).1 ∧
    castL (IntegerBernstein.homZ l h p).2 =
      scaleP ((IntegerBernstein.homZ l h p).1 : ℚ) (homQ l h p)
  | [] => by simp [IntegerBernstein.homZ, castL, homQ, scaleP]
  | a :: p => by
    obtain ⟨hpos, he⟩ := castL_homZ l h p
    have hl := l.den_pos
    have hh := h.den_pos
    have ha := a.den_pos
    refine ⟨by simp only [IntegerBernstein.homZ]; positivity, ?_⟩
    generalize hq : IntegerBernstein.homZ l h p = r at hpos he
    obtain ⟨d, q⟩ := r
    have e1 : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
    have e2 : (l.num : ℚ) = l * l.den := (Rat.mul_den_eq_num l).symm
    have e3 : (h.num : ℚ) = h * h.den := (Rat.mul_den_eq_num h).symm
    have c0 : ∀ q : List ℤ, castL (q ++ [0]) = castL q ++ [0] := by intro q; simp [castL]
    have c1 : ∀ q : List ℤ, castL (0 :: q) = 0 :: castL q := by intro q; simp [castL]
    simp only [IntegerBernstein.homZ, hq, castL_add, castL_scale, castL_binom, c0, c1, homQ,
      scaleP_addP, scaleP_snoc, scaleP_cons0, scaleP_scaleP] at he ⊢
    rw [he]
    simp only [scaleP_scaleP]
    push_cast
    rw [e1, e2, e3]
    refine congrArg₂ addP (congrArg (scaleP · _) (by ring)) (congrArg₂ addP ?_ ?_)
    · exact congrArg (scaleP · (homQ l h p) ++ [0]) (by ring)
    · exact congrArg (0 :: scaleP · (homQ l h p)) (by ring)

theorem homQ_four (l h a b c d : ℚ) : homQ l h [a, b, c, d] =
    [a + b * l + c * l ^ 2 + d * l ^ 3,
     3 * a + b * (2 * l + h) + c * (l ^ 2 + 2 * l * h) + 3 * d * l ^ 2 * h,
     3 * a + b * (l + 2 * h) + c * (h ^ 2 + 2 * l * h) + 3 * d * l * h ^ 2,
     a + b * h + c * h ^ 2 + d * h ^ 3] := by
  simp only [homQ, binomRow, scaleP, addP, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem bernOK_of_homQ {l h : ℚ} {p : List ℚ} (H : ∀ x ∈ homQ l h p, 0 ≤ x) :
    bernOK p l h = true := by
  obtain ⟨hpos, he⟩ := castL_homZ l h p
  rw [bernOK, List.all_eq_true]
  intro z hz
  refine decide_eq_true ?_
  have : (z : ℚ) ∈ castL (IntegerBernstein.homZ l h p).2 := List.mem_map.2 ⟨z, hz, rfl⟩
  rw [he] at this
  obtain ⟨x, hx, e⟩ := List.mem_map.1 this
  have h1 := H x hx
  have h2 : (0 : ℚ) < (IntegerBernstein.homZ l h p).1 := by exact_mod_cast hpos
  have : (0 : ℚ) ≤ z := by rw [← e]; exact mul_nonneg h2.le h1
  exact_mod_cast this

private theorem dot_aux {p0 p1 p2 p3 n0 n1 n2 n3 a0 a1 a2 a3 D : ℚ} (h0 : p0 - n0 = a0 * D)
    (h1 : p1 - n1 = a1 * D) (h2 : p2 - n2 = a2 * D) (h3 : p3 - n3 = a3 * D) (hD : 0 < D)
    {E b : ℚ} (hE : 0 < E) (w0 w1 w2 w3 : ℚ)
    (hw : a0 * w0 + a1 * w1 + (a2 * w2 + a3 * w3) = b * E)
    (hle : n0 * w0 + n1 * w1 + (n2 * w2 + n3 * w3) ≤ p0 * w0 + p1 * w1 + (p2 * w2 + p3 * w3)) :
    0 ≤ b := by
  have h : b * (E * D) =
      p0 * w0 + p1 * w1 + (p2 * w2 + p3 * w3) - (n0 * w0 + n1 * w1 + (n2 * w2 + n3 * w3)) := by
    linear_combination -D * hw - w0 * h0 - w1 * h1 - w2 * h2 - w3 * h3
  have h' : 0 ≤ b * (E * D) := by rw [h]; linarith
  exact nonneg_of_mul_nonneg_left h' (mul_pos hE hD)

theorem bern3N_sound {l h : F} {lq hq : ℚ} (hl : Rep0 l lq) (hh : Rep0 h hq)
    {p0 p1 p2 p3 n0 n1 n2 n3 : ℕ} {a0 a1 a2 a3 D : ℚ} (hD : 0 < D)
    (h0 : (p0 : ℚ) - n0 = a0 * D) (h1 : (p1 : ℚ) - n1 = a1 * D) (h2 : (p2 : ℚ) - n2 = a2 * D)
    (h3 : (p3 : ℚ) - n3 = a3 * D)
    (H : bern3N (mkWt l h) p0 p1 p2 p3 n0 n1 n2 n3 = true) :
    bernOK [a0, a1, a2, a3] lq hq = true := by
  have hE : (0 : ℚ) < (l.d * h.d) ^ 3 := pow_pos (mul_pos hl.1.d_pos hh.1.d_pos) 3
  have el := hl.val
  have eh := hh.val
  simp only [bern3N, cand_eq_true, Nat.ble_eq, dot0, dot1, dot2, dot3, mkWt, Nat.add_eq,
    Nat.mul_eq] at H
  obtain ⟨g0, g1, g2, g3⟩ := H
  rw [← Nat.cast_le (α := ℚ)] at g0 g1 g2 g3
  push_cast at g0 g1 g2 g3
  simp only [el, eh] at g0 g1 g2 g3
  apply bernOK_of_homQ
  rw [homQ_four]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact dot_aux h0 h1 h2 h3 hD hE _ _ _ _ (by ring) g0
  · exact dot_aux h0 h1 h2 h3 hD hE _ _ _ _ (by ring) g1
  · exact dot_aux h0 h1 h2 h3 hD hE _ _ _ _ (by ring) g2
  · exact dot_aux h0 h1 h2 h3 hD hE _ _ _ _ (by ring) g3

theorem cert3N_sound {p0 p1 p2 p3 n0 n1 n2 n3 : ℕ} {a0 a1 a2 a3 D : ℚ} (hD : 0 < D)
    (h0 : (p0 : ℚ) - n0 = a0 * D) (h1 : (p1 : ℚ) - n1 = a1 * D) (h2 : (p2 : ℚ) - n2 = a2 * D)
    (h3 : (p3 : ℚ) - n3 = a3 * D) :
    ∀ (f : ℕ) {l h : F} {lq hq : ℚ}, Rep0 l lq → Rep0 h hq →
      cert3N f p0 p1 p2 p3 n0 n1 n2 n3 l h = true → certRec f [a0, a1, a2, a3] lq hq = true
  | 0, l, h, lq, hq, hl, hh, H => bern3N_sound hl hh hD h0 h1 h2 h3 H
  | f + 1, l, h, lq, hq, hl, hh, H => by
    have H' : bite (bern3N (mkWt l h) p0 p1 p2 p3 n0 n1 n2 n3) true
        (cert3N f p0 p1 p2 p3 n0 n1 n2 n3 l ((l.add h).divN 2) &&&
          cert3N f p0 p1 p2 p3 n0 n1 n2 n3 ((l.add h).divN 2) h) = true := H
    rw [certRec, Bool.or_eq_true]
    cases hb : bern3N (mkWt l h) p0 p1 p2 p3 n0 n1 n2 n3 with
    | true => exact Or.inl (bern3N_sound hl hh hD h0 h1 h2 h3 hb)
    | false =>
      rw [hb, bite_false, cand_eq_true] at H'
      exact Or.inr (by
        rw [cert3N_sound hD h0 h1 h2 h3 f hl (hl.mid hh) H'.1,
          cert3N_sound hD h0 h1 h2 h3 f (hl.mid hh) hh H'.2, Bool.and_self])

theorem cert3_sound {f : ℕ} {c0 c1 c2 c3 l h : F} {a0 a1 a2 a3 lq hq : ℚ} (h0 : F.Rep c0 a0)
    (h1 : F.Rep c1 a1) (h2 : F.Rep c2 a2) (h3 : F.Rep c3 a3) (hl : Rep0 l lq) (hh : Rep0 h hq)
    (H : cert3 f c0 c1 c2 c3 l h = true) : certRec f [a0, a1, a2, a3] lq hq = true := by
  have hD : (0 : ℚ) < c0.d * c1.d * (c2.d * c3.d) :=
    mul_pos (mul_pos h0.d_pos h1.d_pos) (mul_pos h2.d_pos h3.d_pos)
  refine cert3N_sound hD ?_ ?_ ?_ ?_ f hl hh H
  · simp only [Nat.mul_eq]; push_cast
    linear_combination ((c1.d : ℚ) * (c2.d * c3.d)) * h0.2
  · simp only [Nat.mul_eq]; push_cast
    linear_combination ((c0.d : ℚ) * (c2.d * c3.d)) * h1.2
  · simp only [Nat.mul_eq]; push_cast
    linear_combination ((c3.d : ℚ) * (c0.d * c1.d)) * h2.2
  · simp only [Nat.mul_eq]; push_cast
    linear_combination ((c2.d : ℚ) * (c0.d * c1.d)) * h3.2

theorem homQ_five (l h a b c d e : ℚ) : homQ l h [a, b, c, d, e] =
    [a + b * l + c * l ^ 2 + d * l ^ 3 + e * l ^ 4,
     4 * a + b * (3 * l + h) + c * (2 * l ^ 2 + 2 * l * h) + d * (l ^ 3 + 3 * l ^ 2 * h) +
       4 * e * l ^ 3 * h,
     6 * a + 3 * b * (l + h) + c * (l ^ 2 + h ^ 2 + 4 * l * h) + 3 * d * (l ^ 2 * h + l * h ^ 2) +
       6 * e * l ^ 2 * h ^ 2,
     4 * a + b * (l + 3 * h) + c * (2 * l * h + 2 * h ^ 2) + d * (3 * l * h ^ 2 + h ^ 3) +
       4 * e * l * h ^ 3,
     a + b * h + c * h ^ 2 + d * h ^ 3 + e * h ^ 4] := by
  simp only [homQ, binomRow, scaleP, addP, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem dot_aux5 {p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 a0 a1 a2 a3 a4 D : ℚ}
    (h0 : p0 - n0 = a0 * D) (h1 : p1 - n1 = a1 * D) (h2 : p2 - n2 = a2 * D)
    (h3 : p3 - n3 = a3 * D) (h4 : p4 - n4 = a4 * D) (hD : 0 < D)
    {E b : ℚ} (hE : 0 < E) (e w0 w1 w2 w3 w4 : ℚ)
    (hw : a0 * e * w0 + a1 * e * w1 + (a2 * e * w2 + a3 * e * w3) + a4 * w4 = b * E)
    (hle : n0 * e * w0 + n1 * e * w1 + (n2 * e * w2 + n3 * e * w3) + n4 * w4 ≤
      p0 * e * w0 + p1 * e * w1 + (p2 * e * w2 + p3 * e * w3) + p4 * w4) : 0 ≤ b := by
  have h : b * (E * D) = p0 * e * w0 + p1 * e * w1 + (p2 * e * w2 + p3 * e * w3) + p4 * w4 -
      (n0 * e * w0 + n1 * e * w1 + (n2 * e * w2 + n3 * e * w3) + n4 * w4) := by
    linear_combination -D * hw - e * w0 * h0 - e * w1 * h1 - e * w2 * h2 - e * w3 * h3 - w4 * h4
  have h' : 0 ≤ b * (E * D) := by rw [h]; linarith
  exact nonneg_of_mul_nonneg_left h' (mul_pos hE hD)

theorem bern4N_sound {l h : F} {lq hq : ℚ} (hl : Rep0 l lq) (hh : Rep0 h hq)
    {p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 : ℕ} {a0 a1 a2 a3 a4 D : ℚ} (hD : 0 < D)
    (h0 : (p0 : ℚ) - n0 = a0 * D) (h1 : (p1 : ℚ) - n1 = a1 * D) (h2 : (p2 : ℚ) - n2 = a2 * D)
    (h3 : (p3 : ℚ) - n3 = a3 * D) (h4 : (p4 : ℚ) - n4 = a4 * D)
    (H : bern4N (mkWt l h) p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 = true) :
    bernOK [a0, a1, a2, a3, a4] lq hq = true := by
  have hE : (0 : ℚ) < (l.d * h.d) ^ 4 := pow_pos (mul_pos hl.1.d_pos hh.1.d_pos) 4
  have el := hl.val
  have eh := hh.val
  simp only [bern4N, cand_eq_true, Nat.ble_eq, quad0, quad1, quad2, quad3, quad4, dot0, dot3,
    mkWt, Nat.add_eq, Nat.mul_eq] at H
  obtain ⟨g0, g1, g2, g3, g4⟩ := H
  rw [← Nat.cast_le (α := ℚ)] at g0 g1 g2 g3 g4
  push_cast at g0 g1 g2 g3 g4
  simp only [el, eh] at g0 g1 g2 g3 g4
  apply bernOK_of_homQ
  rw [homQ_five]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact dot_aux5 h0 h1 h2 h3 h4 hD hE _ _ _ _ _ _ (by ring) g0
  · exact dot_aux5 h0 h1 h2 h3 h4 hD hE _ _ _ _ _ _ (by ring) g1
  · exact dot_aux5 h0 h1 h2 h3 h4 hD hE _ _ _ _ _ _ (by ring) g2
  · exact dot_aux5 h0 h1 h2 h3 h4 hD hE _ _ _ _ _ _ (by ring) g3
  · exact dot_aux5 h0 h1 h2 h3 h4 hD hE _ _ _ _ _ _ (by ring) g4

theorem cert4N_sound {p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 : ℕ} {a0 a1 a2 a3 a4 D : ℚ} (hD : 0 < D)
    (h0 : (p0 : ℚ) - n0 = a0 * D) (h1 : (p1 : ℚ) - n1 = a1 * D) (h2 : (p2 : ℚ) - n2 = a2 * D)
    (h3 : (p3 : ℚ) - n3 = a3 * D) (h4 : (p4 : ℚ) - n4 = a4 * D) :
    ∀ (f : ℕ) {l h : F} {lq hq : ℚ}, Rep0 l lq → Rep0 h hq →
      cert4N f p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 l h = true →
      certRec f [a0, a1, a2, a3, a4] lq hq = true
  | 0, l, h, lq, hq, hl, hh, H => bern4N_sound hl hh hD h0 h1 h2 h3 h4 H
  | f + 1, l, h, lq, hq, hl, hh, H => by
    have H' : bite (bern4N (mkWt l h) p0 p1 p2 p3 p4 n0 n1 n2 n3 n4) true
        (cert4N f p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 l ((l.add h).divN 2) &&&
          cert4N f p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 ((l.add h).divN 2) h) = true := H
    rw [certRec, Bool.or_eq_true]
    cases hb : bern4N (mkWt l h) p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 with
    | true => exact Or.inl (bern4N_sound hl hh hD h0 h1 h2 h3 h4 hb)
    | false =>
      rw [hb, bite_false, cand_eq_true] at H'
      exact Or.inr (by
        rw [cert4N_sound hD h0 h1 h2 h3 h4 f hl (hl.mid hh) H'.1,
          cert4N_sound hD h0 h1 h2 h3 h4 f (hl.mid hh) hh H'.2, Bool.and_self])

theorem cert4_sound {f : ℕ} {c0 c1 c2 c3 c4 l h : F} {a0 a1 a2 a3 a4 lq hq : ℚ}
    (h0 : F.Rep c0 a0) (h1 : F.Rep c1 a1) (h2 : F.Rep c2 a2) (h3 : F.Rep c3 a3) (h4 : F.Rep c4 a4)
    (hl : Rep0 l lq) (hh : Rep0 h hq) (H : cert4 f c0 c1 c2 c3 c4 l h = true) :
    certRec f [a0, a1, a2, a3, a4] lq hq = true := by
  have hD : (0 : ℚ) < c0.d * c1.d * (c2.d * c3.d) * c4.d :=
    mul_pos (mul_pos (mul_pos h0.d_pos h1.d_pos) (mul_pos h2.d_pos h3.d_pos)) h4.d_pos
  refine cert4N_sound hD ?_ ?_ ?_ ?_ ?_ f hl hh H
  · simp only [Nat.mul_eq]; push_cast
    linear_combination ((c1.d : ℚ) * (c2.d * c3.d * c4.d)) * h0.2
  · simp only [Nat.mul_eq]; push_cast
    linear_combination ((c0.d : ℚ) * (c2.d * c3.d * c4.d)) * h1.2
  · simp only [Nat.mul_eq]; push_cast
    linear_combination ((c3.d : ℚ) * (c0.d * c1.d * c4.d)) * h2.2
  · simp only [Nat.mul_eq]; push_cast
    linear_combination ((c2.d : ℚ) * (c0.d * c1.d * c4.d)) * h3.2
  · simp only [Nat.mul_eq]; push_cast
    linear_combination ((c0.d : ℚ) * c1.d * (c2.d * c3.d)) * h4.2

/-! ### Pieces -/

theorem rep_two : F.Rep ⟨2, 0, 1⟩ 2 := ⟨Nat.one_pos, by norm_num⟩
theorem rep_one : F.Rep ⟨1, 0, 1⟩ 1 := ⟨Nat.one_pos, by norm_num⟩
theorem rep_zero : F.Rep ⟨0, 0, 1⟩ 0 := ⟨Nat.one_pos, by norm_num⟩
theorem rep_neg_one : F.Rep ⟨0, 1, 1⟩ (-1) := ⟨Nat.one_pos, by norm_num⟩

/-- The profile constants represent what they stand for. -/
structure PrF.Rep (P : PrF) (pr : Prof) : Prop where
  A2 : F.Rep P.A2 (pr.A / 2)
  err : F.Rep P.err pr.err
  u : F.Rep P.u pr.u
  u2 : F.Rep P.u2 (pr.u * pr.u)
  k0 : F.Rep P.k0 (pr.u ^ 2 * pr.A / 6 - pr.C * pr.u ^ 3 * pr.u0)
  k1 : F.Rep P.k1 (pr.u * pr.A / 2 - pr.u ^ 2 * pr.err / 2 -
    pr.C * pr.u ^ 2 * (pr.u0 + pr.u * pr.u1))
  k2 : F.Rep P.k2 (pr.u * pr.err / 2 + pr.C * pr.u ^ 2 * pr.u1)
  k3 : F.Rep P.k3 (pr.err + 2 * pr.C * pr.u0)
  k4 : F.Rep P.k4 (2 * pr.C * pr.u1)
  k5 : F.Rep P.k5 (pr.A / 2 + pr.A / 6)
  h1 : 0 ≤ pr.err
  h2 : 0 ≤ pr.C
  h3 : 0 ≤ pr.u0
  h4 : 0 ≤ pr.u1
  h5 : 0 < pr.u

theorem mkPrF_rep {pr : Prof} (h : prOK pr = true) : (mkPrF pr).Rep pr := by
  have A := rep_ofQ pr.A
  have e := rep_ofQ pr.err
  have C := rep_ofQ pr.C
  have u0 := rep_ofQ pr.u0
  have u1 := rep_ofQ pr.u1
  have u := rep_ofQ pr.u
  have u2 := u.mul u
  have cu2 := C.mul u2
  simp only [prOK, cand_eq_true, e.nonneg_iff, C.nonneg_iff, u0.nonneg_iff, u1.nonneg_iff,
    u.pos_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(A.divN (k := 2) (by norm_num)).of_eq (by norm_num), e, u, u2, ?_, ?_, ?_, ?_, ?_, ?_, h1, h2, h3, h4, h5⟩
  · exact (((u2.mul A).divN (k := 6) (by norm_num)).sub ((cu2.mul u).mul u0)).of_eq
      (by push_cast; ring)
  · exact ((((u.mul A).divN (k := 2) (by norm_num)).sub
      ((u2.mul e).divN (k := 2) (by norm_num))).sub (cu2.mul (u0.add (u.mul u1)))).of_eq
      (by push_cast; ring)
  · exact (((u.mul e).divN (k := 2) (by norm_num)).add (cu2.mul u1)).of_eq (by push_cast; ring)
  · exact (e.add ((C.mul u0).mulN 2)).of_eq (by push_cast; ring)
  · exact ((C.mul u1).mulN 2).of_eq (by push_cast; ring)
  · exact ((A.divN (k := 2) (by norm_num)).add (A.divN (k := 6) (by norm_num))).of_eq
      (by push_cast; ring)

/-- What a piece test on fractions says about the rational data. -/
theorem pieceN_sound {f : ℕ} {P : PrF} {pr : Prof} (hP : P.Rep pr) {slow : Bool} {x : StF}
    {σ : St} (hx : x.Rep σ) {Q : List (ℚ × ℚ)} {k : ℕ} {l h A0 A1 B0 B1 J c0 c1 c2 t0 t1 t2 v1 v2 : F}
    {ql qh a0 a1 b0 b1 j d0 d1 d2 e0 e1 e2 g1 g2 : ℚ} (hl : l = ofQ ql) (hh : h = ofQ qh)
    (hA0 : F.Rep A0 a0) (hA1 : F.Rep A1 a1) (hB0 : F.Rep B0 b0) (hB1 : F.Rep B1 b1)
    (hJ : F.Rep J j) (hc0 : F.Rep c0 d0) (hc1 : F.Rep c1 d1) (hc2 : F.Rep c2 d2)
    (ht0 : F.Rep t0 e0) (ht1 : F.Rep t1 e1) (ht2 : F.Rep t2 e2)
    (hv1 : F.Rep v1 g1) (hv2 : F.Rep v2 g2) {q3 : ℚ} (h3 : F.Rep x.i3 q3)
    (H : pieceN f P slow x Q k l h A0 A1 B0 B1 J c0 c1 c2 t0 t1 t2 v1 v2 = true) :
    (σ.k = k ∧ headGe Q qh = true ∧ ql < qh ∧ 0 ≤ ql ∧ qh ≤ 2 ∧ 0 ≤ b1 ∧ b0 + j ≤ pr.A / 2) ∧
    (slow = true ∨ (certRec f (integralP [d0, d1, d2, q3] a0 a1) ql qh = true ∧
      ((pr.u ≤ ql ∧ certRec f (tailUP [e0, e1, e2, q3] pr.A σ.inter σ.slope pr.err σ.neg σ.mom
          a0 a1 b0 b1 pr.C pr.u0 pr.u1 pr.u) ql qh = true) ∨
       (qh ≤ pr.u ∧ certRec f (tailTP [d0, g1, g2, q3] pr.A σ.inter σ.slope pr.err σ.neg σ.mom
          a0 a1 b0 b1 pr.C pr.u0 pr.u1) ql qh = true)))) := by
  subst hl hh
  have rl := rep_ofQ ql
  have rh := rep_ofQ qh
  simp only [pieceN, cand_eq_true, rl.lt_iff rh, rl.nonneg_iff, rh.le_iff rep_two, hB1.nonneg_iff,
    (hB0.add hJ).le_iff hP.A2, Nat.beq_eq, hx.hk] at H
  obtain ⟨m1, m2, g3, g4, g5, g6, g7, g8⟩ := H
  refine ⟨⟨m1, headGeF_sound rh m2, g3, g4, g5, g6, g7⟩, ?_⟩
  have hint : cert3 f (c0.sub A1) (c1.add A0) c2 x.i3 (ofQ ql) (ofQ qh) = true →
      certRec f (integralP [d0, d1, d2, q3] a0 a1) ql qh = true := by
    intro g
    have := cert3_sound (hc0.sub hA1) (hc1.add hA0) hc2 h3 (rep0_ofQ g4)
      (rep0_ofQ (g4.trans g3.le)) g
    have e : integralP [d0, d1, d2, q3] a0 a1 = [d0 - a1, d1 + a0, d2, q3] := by
      simp [integralP, addP, sub_eq_add_neg]
    rw [e]; exact this
  cases hs : P.u.le (ofQ ql) with
  | false =>
    rw [hs, bite_false] at g8
    cases hs' : (ofQ qh).le P.u with
    | false => rw [hs', bite_false] at g8; exact Or.inl g8
    | true =>
      rw [hs', bite_true, cand_eq_true] at g8
      refine Or.inr ⟨hint g8.1, Or.inr ⟨(rh.le_iff hP.u).1 hs', ?_⟩⟩
      have r2 := ((hv2.add hP.k5).sub hB0).add ((hx.hm.divN (k := 8) (by norm_num)).sub
        (hx.ha.divN (k := 6) (by norm_num)))
      have r3 := h3.sub (hP.k3.add ((hx.hb.add hx.hn).divN (k := 6) (by norm_num)))
      have := cert4_sound (hc0.sub hA1) (hv1.add (hA0.add hB1)) r2 r3 hP.k4.neg (rep0_ofQ g4)
        (rep0_ofQ (g4.trans g3.le)) g8.2
      refine Eq.trans (congrArg (fun p => certRec f p ql qh) ?_) this
      simp only [tailTP, addP, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  | true =>
    rw [hs, bite_true, cand_eq_true] at g8
    refine Or.inr ⟨hint g8.1, Or.inl ⟨(hP.u.le_iff rl).1 hs, ?_⟩⟩
    · have r0 := ((ht0.add hP.k0).add ((hP.u.mul hB1).sub hA1)).add
        (hP.u2.mul (((hx.hm.divN (k := 8) (by norm_num)).sub
          (hx.ha.divN (k := 6) (by norm_num))).sub ((hP.u.mul hx.hn).divN (k := 24) (by norm_num))))
      have r1 := ((ht1.add hP.k1).add (hA0.sub (hP.u.mul hB0))).sub
        (hP.u2.mul ((hx.hb.divN (k := 6) (by norm_num)).add
          (hx.hn.divN (k := 8) (by norm_num))))
      have := cert3_sound r0 r1 (ht2.sub hP.k2) h3 (rep0_ofQ g4) (rep0_ofQ (g4.trans g3.le)) g8.2
      refine Eq.trans (congrArg (fun p => certRec f p ql qh) ?_) this
      simp only [tailUP, addP, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- The two tail tests of `pieceFast` when `u` is not inside the piece. -/
private theorem tail_ifs {f : ℕ} {u l h : ℚ} {p q : List ℚ} (hlh : l < h)
    (H : (u ≤ l ∧ certRec f q l h = true) ∨ (h ≤ u ∧ certRec f p l h = true)) :
    (if l < u then certRec f p l (min h u) else true) = true ∧
    (if u < h then certRec f q (max l u) h else true) = true := by
  rcases H with ⟨hu, H⟩ | ⟨hu, H⟩
  · rw [if_neg (not_lt.2 hu), if_pos (lt_of_le_of_lt hu hlh), max_eq_left hu]
    exact ⟨rfl, H⟩
  · rw [if_pos (lt_of_lt_of_le hlh hu), if_neg (not_lt.2 hu), min_eq_left hu]
    exact ⟨H, rfl⟩

theorem pieceS_sound {f : ℕ} {pr : Prof} (hP : prOK pr = true) {σ σ' : St} {s : ℚ}
    {pc : Piece} {k : List (ℚ × ℚ) → Bool} (hI : len4 σ.I = true) (hσ : σ.k ≤ pr.hs.length)
    (H : pieceS f pr (mkPrF pr) σ (pr.hs.drop σ.k) s σ' pc k = true) :
    pieceStep f pr σ s σ' pc = true ∧ len4 σ'.I = true ∧ σ'.k ≤ pr.hs.length ∧
      k (pr.hs.drop σ'.k) = true := by
  have hP := mkPrF_rep hP
  simp only [pieceS, cand_eq_true, (rep_ofQ pc.l).eq_iff (rep_ofQ s)] at H
  obtain ⟨hs, H⟩ := H
  obtain ⟨h1, hI', hle, H⟩ := stepK_sound (rep_ofQ pc.l) hI hσ H
  rw [cand_eq_true] at H
  obtain ⟨H, hk⟩ := H
  refine ⟨?_, hI', hle, hk⟩
  simp only [pieceStep, hs, decide_true, h1, Bool.true_and, hs ▸ h1]
  have hx := St.toF_rep hI'
  obtain ⟨q0, q1, q2, q3, eI, r0, r1, r2, r3⟩ := hx.hI
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, H⟩ := pieceN_sound hP hx rfl rfl (rep_ofQ pc.A0)
    (rep_ofQ pc.A1) (rep_ofQ pc.B0) (rep_ofQ pc.B1) hP.err r0 r1 r2 r0 r1 r2 r1 r2 r3 H
  rcases H with H | ⟨H1, H2⟩
  · exact H
  · rw [← eI] at H1 H2
    obtain ⟨t1, t2⟩ := tail_ifs a3 H2
    simp only [pieceFast, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, hP.h1⟩, hP.h2⟩, hP.h3⟩, hP.h4⟩, hP.h5⟩,
      H1⟩, t1⟩, t2⟩

/-! ### Pieces with jumps -/

/-- The sum of `g` over the passed jumps, over the rationals. -/
def sumJQ (g : ℚ → ℚ → ℚ) (z : ℚ) (js : List (ℚ × ℚ)) : ℚ :=
  ((passedJ js z).map fun p => g p.1 p.2).sum

theorem sumJ_rep {gF : F → F → F} {g : ℚ → ℚ → ℚ}
    (hg : ∀ x y a b, F.Rep x a → F.Rep y b → F.Rep (gF x y) (g a b)) {x : F} {z : ℚ}
    (hx : F.Rep x z) : ∀ js, F.Rep (sumJ gF x js) (sumJQ g z js)
  | [] => rep_zero
  | p :: js => by
    have ih := sumJ_rep hg hx js
    change F.Rep (bite ((ofQ p.1).le x) ((gF (ofQ p.1) (ofQ p.2)).add (sumJ gF x js))
      (sumJ gF x js)) _
    by_cases h : p.1 ≤ z
    · rw [((rep_ofQ p.1).le_iff hx).2 h, bite_true]
      have := (hg _ _ _ _ (rep_ofQ p.1) (rep_ofQ p.2)).add ih
      simpa [sumJQ, passedJ, List.filter_cons, h] using this
    · rw [Bool.eq_false_iff.2 (fun e => h (((rep_ofQ p.1).le_iff hx).1 e)), bite_false]
      simpa [sumJQ, passedJ, List.filter_cons, h] using ih

theorem absF_rep {x : F} {a : ℚ} (h : F.Rep x a) : F.Rep x.absF |a| := by
  unfold F.absF
  cases hb : Nat.ble x.n x.p with
  | true => rw [bite_true, abs_of_nonneg (h.nonneg_iff.1 hb)]; exact h
  | false =>
    have : ¬ 0 ≤ a := fun e => by have := h.nonneg_iff.2 e; rw [F.nonneg, hb] at this; simp at this
    rw [bite_false, abs_of_neg (not_le.1 this)]; exact h.neg

theorem absSum_rep : ∀ js : List (ℚ × ℚ), F.Rep (absSum js) (js.map fun p => |p.2|).sum
  | [] => rep_zero
  | p :: js => by
    show F.Rep ((ofQ p.2).absF.add (absSum js)) _
    rw [List.map_cons, List.sum_cons]
    exact (absF_rep (rep_ofQ p.2)).add (absSum_rep js)

theorem jposOK_sound : ∀ {js : List (ℚ × ℚ)}, jposOK js = true →
    js.all (fun p => decide (0 ≤ p.1)) = true
  | [], _ => rfl
  | p :: js, h => by
    have h' : ((ofQ p.1).nonneg &&& jposOK js) = true := h
    rw [cand_eq_true, (rep_ofQ p.1).nonneg_iff] at h'
    simp only [List.all_cons, h'.1, decide_true, jposOK_sound h'.2, Bool.and_self]

theorem noJumpF_sound {l h : F} {ql qh : ℚ} (hl : F.Rep l ql) (hh : F.Rep h qh) :
    ∀ {js : List (ℚ × ℚ)}, noJumpF l h js = true → noJumpIn js ql qh = true
  | [], _ => rfl
  | p :: js, H => by
    have H' : (bite ((ofQ p.1).le l) true (h.le (ofQ p.1)) &&& noJumpF l h js) = true := H
    rw [cand_eq_true] at H'
    obtain ⟨h1, h2⟩ := H'
    have ih : noJumpIn js ql qh = true := noJumpF_sound hl hh h2
    have hp : p.1 ≤ ql ∨ qh ≤ p.1 := by
      cases hb : (ofQ p.1).le l with
      | true => exact Or.inl (((rep_ofQ p.1).le_iff hl).1 hb)
      | false => rw [hb, bite_false] at h1; exact Or.inr ((hh.le_iff (rep_ofQ p.1)).1 h1)
    unfold noJumpIn at ih ⊢
    simp only [List.all_cons, hp, decide_true, ih, Bool.and_self]

theorem addP_jQ (js : List (ℚ × ℚ)) : ∀ q0 q1 q2 q3 : ℚ, addP [q0, q1, q2, q3] (jQ js) =
    [q0 + (js.map fun p => p.2 * p.1 * p.1).sum / 2, q1 - (js.map fun p => p.2 * p.1).sum,
      q2 + (js.map fun p => p.2).sum / 2, q3] := by
  induction js with
  | nil => intro q0 q1 q2 q3; simp [jQ, sumP, addP]
  | cons p js ih =>
    intro q0 q1 q2 q3
    have e : jQ (p :: js) = addP (jq1 p) (jQ js) := rfl
    rw [e, ← addP_assoc]
    simp only [jq1, addP, ih, List.map_cons, List.sum_cons, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem addP_jD (u : ℚ) (js : List (ℚ × ℚ)) : ∀ q0 q1 q2 q3 : ℚ,
    addP [q0, q1, q2, q3] (scaleP (-u) (jD js)) =
      [q0 + u * ((js.map fun p => |p.2| * p.1).sum / 2), q1 - u * ((js.map fun p => |p.2|).sum / 2),
        q2, q3] := by
  induction js with
  | nil => intro q0 q1 q2 q3; simp [jD, sumP, addP, scaleP]
  | cons p js ih =>
    intro q0 q1 q2 q3
    have e : jD (p :: js) = addP (jd1 p) (jD js) := rfl
    rw [e, scaleP_addP, ← addP_assoc]
    simp only [jd1, scaleP, List.map_cons, List.map_nil, addP] at ih ⊢
    rw [ih]
    simp only [List.sum_cons, List.cons.injEq, and_true]
    refine ⟨?_, ?_⟩ <;> ring

theorem addP_negX (js : List (ℚ × ℚ)) (q0 q1 q2 q3 : ℚ) :
    addP [q0, q1, q2, q3] (negX (jD js)) =
      [q0, q1 + (js.map fun p => |p.2| * p.1).sum / 2, q2 - (js.map fun p => |p.2|).sum / 2, q3] := by
  have key : ∀ (js : List (ℚ × ℚ)) (q1 q2 q3 : ℚ), addP [q1, q2, q3] (scaleP (-1) (jD js)) =
      [q1 + (js.map fun p => |p.2| * p.1).sum / 2, q2 - (js.map fun p => |p.2|).sum / 2, q3] := by
    intro js
    induction js with
    | nil => intro q1 q2 q3; simp [jD, sumP, addP, scaleP]
    | cons p js ih =>
      intro q1 q2 q3
      have e : jD (p :: js) = addP (jd1 p) (jD js) := rfl
      rw [e, scaleP_addP, ← addP_assoc]
      simp only [jd1, scaleP, List.map_cons, List.map_nil, addP] at ih ⊢
      rw [ih]
      simp only [List.sum_cons, List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩ <;> ring
  simp only [negX, addP, key, add_zero]

theorem pieceSJ_sound {f : ℕ} {pr : Prof} {js : List (ℚ × ℚ)} (hP : prOK pr = true)
    (hj : jposOK js = true) {σ σ' : St} {s : ℚ}
    {pc : Piece} {k : List (ℚ × ℚ) → Bool} (hI : len4 σ.I = true) (hσ : σ.k ≤ pr.hs.length)
    (H : pieceSJ f pr js (mkPrF pr) σ (pr.hs.drop σ.k) s σ' pc k = true) :
    pieceStepJ f pr js σ s σ' pc = true ∧ len4 σ'.I = true ∧ σ'.k ≤ pr.hs.length ∧
      k (pr.hs.drop σ'.k) = true := by
  have hP := mkPrF_rep hP
  simp only [pieceSJ, cand_eq_true, (rep_ofQ pc.l).eq_iff (rep_ofQ s)] at H
  obtain ⟨hs, H⟩ := H
  obtain ⟨h1, hI', hle, H⟩ := stepK_sound (rep_ofQ pc.l) hI hσ H
  simp only [cand_eq_true] at H
  obtain ⟨hn, H, hk⟩ := H
  refine ⟨?_, hI', hle, hk⟩
  simp only [pieceStepJ, hs, decide_true, h1, Bool.true_and, hs ▸ h1]
  have hn := noJumpF_sound (rep_ofQ pc.l) (rep_ofQ pc.h) hn
  have hx := St.toF_rep hI'
  obtain ⟨q0, q1, q2, q3, eI, r0, r1, r2, r3⟩ := hx.hI
  have z := rep_ofQ pc.l
  have s0 := (sumJ_rep (gF := fun v J => (J.mul v).mul v) (g := fun v J => J * v * v)
    (fun x y a b hx hy => (hy.mul hx).mul hx) z js).divN (k := 2) (by norm_num)
  have s1 := sumJ_rep (gF := fun v J => J.mul v) (g := fun v J => J * v)
    (fun x y a b hx hy => hy.mul hx) z js
  have s2 := (sumJ_rep (gF := fun _ J => J) (g := fun _ J => J)
    (fun x y a b hx hy => hy) z js).divN (k := 2) (by norm_num)
  have d0 := (sumJ_rep (gF := fun v J => J.absF.mul v) (g := fun v J => |J| * v)
    (fun x y a b hx hy => (absF_rep hy).mul hx) z js).divN (k := 2) (by norm_num)
  have d1 := (sumJ_rep (gF := fun _ J => J.absF) (g := fun _ J => |J|)
    (fun x y a b hx hy => absF_rep hy) z js).divN (k := 2) (by norm_num)
  have c0 := r0.add s0
  have c1 := r1.sub s1
  have c2 := r2.add s2
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, H⟩ := pieceN_sound hP hx rfl rfl (rep_ofQ pc.A0)
    (rep_ofQ pc.A1) (rep_ofQ pc.B0) (rep_ofQ pc.B1)
    (hP.err.add ((absSum_rep js).divN (k := 2) (by norm_num))) c0 c1 c2
    (c0.add (hP.u.mul d0)) (c1.sub (hP.u.mul d1)) c2 (c1.add d0) (c2.sub d1) r3 H
  rcases H with H | ⟨H1, H2⟩
  · exact H
  · push_cast at H1 H2 a7
    have eQ : addP (σ'.agg pr.hs).I (jQ (passedJ js pc.l)) =
        [q0 + sumJQ (fun v J => J * v * v) pc.l js / 2, q1 - sumJQ (fun v J => J * v) pc.l js,
          q2 + sumJQ (fun _ J => J) pc.l js / 2, q3] := by
      show addP σ'.I _ = _
      rw [eI, addP_jQ]; rfl
    obtain ⟨t1, t2⟩ := tail_ifs a3 H2
    simp only [pieceFastJ, eQ, addP_jD, addP_negX, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, hn⟩, jposOK_sound hj⟩, a6⟩, by rw [add_assoc]; exact a7⟩,
      hP.h1⟩, hP.h2⟩, hP.h3⟩, hP.h4⟩, hP.h5⟩, H1⟩, t1⟩, t2⟩

/-! ### Cells -/

structure CeF.Rep (C : CeF) (g S0 err : ℚ) : Prop where
  rg : F.Rep C.g g
  rs : F.Rep C.s0 (1 / S0)
  r3 : F.Rep C.g3 (g / (1 - 3 * g))
  re : F.Rep C.err err
  h0 : 0 ≤ g

theorem mkCeF_rep {g S0 err : ℚ} (h : ceOK g S0 = true) : (mkCeF g S0 err).Rep g S0 err := by
  have hg := rep_ofQ g
  have h3 := (rep_one.sub (hg.mulN 3)).of_eq (b := 1 - 3 * g) (by push_cast; ring)
  simp only [ceOK, cand_eq_true, hg.nonneg_iff, h3.pos_iff, (rep_ofQ S0).pos_iff] at h
  exact ⟨hg, rep_one.divP (rep_ofQ S0) h.2.2, hg.divP h3 h.2.1, rep_ofQ err, h.1⟩

theorem endN_sound {C : CeF} {g S0 err : ℚ} (hC : C.Rep g S0 err) {r2 rr w K y : F}
    {r α β z v : ℚ} (h2 : F.Rep r2 (2 * r)) (hrr : F.Rep rr (r * r)) (hr : 0 < r)
    (hw : F.Rep w (1 - g * z)) (hK : F.Rep K (α + β * z)) (hy : F.Rep y v)
    (H : endN C r2 rr w K y = true) :
    0 < 1 - g * z ∧ 0 < α + β * z ∧ v ≤ tangentQ g r α β z ∧ -v * (g / (1 - 3 * g)) ≤ err := by
  simp only [endN, cand_eq_true, hw.pos_iff, hK.pos_iff, (hy.neg.mul hC.r3).le_iff hC.re] at H
  obtain ⟨h1, h2', h3, h4⟩ := H
  rw [(hy.add (hC.rg.divP hw h1)).le_iff ((h2.sub hK).divP hrr (mul_pos hr hr))] at h3
  refine ⟨h1, h2', ?_, h4⟩
  have e : (2 * r - (α + β * z)) / (r * r) = 2 / r - (α + β * z) / r ^ 2 := by
    field_simp
  rw [e] at h3
  unfold tangentQ; linarith

theorem cellN_sound {C : CeF} {g S0 err : ℚ} (hC : C.Rep g S0 err) {Q : List (ℚ × ℚ)}
    {st : Agg} (hQ : st.Q = Q) {a b s : F} (ha : F.Rep a st.inter) (hb : F.Rep b st.slope)
    {c : Cell} (hs : F.Rep s c.l)
    (H : cellN C Q a b s (ofQ c.l) (ofQ c.h) (ofQ c.r) (ofQ c.α) (ofQ c.β) = true) :
    cellFast g S0 err st c = true := by
  have l := rep_ofQ c.l
  have h := rep_ofQ c.h
  have r := rep_ofQ c.r
  have α := rep_ofQ c.α
  have β := rep_ofQ c.β
  have K := α.add (β.mul l)
  have K' := α.add (β.mul h)
  have r2 := (r.mulN 2).of_eq (b := 2 * c.r) (by push_cast; ring)
  have β2 := (β.mulN 2)
  simp only [cellN, cand_eq_true, r.pos_iff, l.lt_iff h, hC.rs.lt_iff K] at H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  obtain ⟨p1, p2, p3, p4⟩ := endN_sound hC r2 (r.mul r) h2 (rep_one.sub (hC.rg.mul hs)) K
    (ha.add (hb.mul l)) h6
  obtain ⟨p1', p2', p3', p4'⟩ := endN_sound hC r2 (r.mul r) h2 (rep_one.sub (hC.rg.mul h)) K'
    (ha.add (hb.mul h)) h7
  have h5' : 1 / S0 < c.α + c.β * c.h ∨ (c.h = 2 ∧ 0 ≤ c.α + 2 * c.β) ∧ c.β < -1 / 2 := by
    cases hb' : C.s0.lt ((ofQ c.α).add ((ofQ c.β).mul (ofQ c.h))) with
    | true => exact Or.inl ((hC.rs.lt_iff K').1 hb')
    | false =>
      rw [hb', bite_false] at h5
      simp only [cand_eq_true, h.eq_iff rep_two, (α.add β2).nonneg_iff, β2.lt_iff rep_neg_one] at h5
      obtain ⟨e1, e2, e3⟩ := h5
      push_cast at e2 e3
      exact Or.inr ⟨⟨e1, by linarith⟩, by linarith⟩
  have hd : headGe st.Q c.h = true := hQ ▸ headGeF_sound h h1
  simp only [cellFast, cellOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hd, ⟨⟨⟨⟨⟨⟨⟨hC.h0, h2⟩, h3⟩, p1'⟩, p1⟩, p2⟩, p2'⟩, p3⟩, p3'⟩, h4⟩, h5'⟩, p4⟩, p4'⟩

theorem cellS_sound {g S0 err : ℚ} (hC : ceOK g S0 = true) {hs : List (ℚ × ℚ)} {σ σ' : St} {s : ℚ}
    {c : Cell} {k : List (ℚ × ℚ) → Bool} (hI : len4 σ.I = true) (hσ : σ.k ≤ hs.length)
    (H : cellS (mkCeF g S0 err) σ (hs.drop σ.k) s σ' c k = true) :
    cellStep g S0 err hs σ s σ' c = true ∧ len4 σ'.I = true ∧ σ'.k ≤ hs.length ∧
      k (hs.drop σ'.k) = true := by
  simp only [cellS, cand_eq_true, (rep_ofQ c.l).eq_iff (rep_ofQ s)] at H
  obtain ⟨e, H⟩ := H
  obtain ⟨h1, hI', hle, H⟩ := stepK_sound (rep_ofQ c.l) hI hσ H
  rw [cand_eq_true] at H
  refine ⟨?_, hI', hle, H.2⟩
  have := cellN_sound (mkCeF_rep (err := err) hC) (st := σ'.agg hs) rfl (rep_ofQ _) (rep_ofQ _)
    (c := c) (e ▸ rep_ofQ s) H.1
  simp only [cellStep, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨e, h1⟩, this⟩

theorem shiftF_rep {x : F} {z : ℚ} (hx : F.Rep x z) :
    ∀ js, F.Rep (shiftF x js) (shiftQ js z)
  | [] => rep_zero
  | p :: js => by
    have ih := shiftF_rep hx js
    change F.Rep (bite ((ofQ p.1).le x) ((ofQ p.2).add (shiftF x js)) (shiftF x js)) _
    have e : shiftQ (p :: js) z = (if p.1 ≤ z then p.2 else 0) + shiftQ js z := by simp [shiftQ]
    by_cases h : p.1 ≤ z
    · rw [((rep_ofQ p.1).le_iff hx).2 h, bite_true, e, if_pos h]
      exact (rep_ofQ p.2).add ih
    · rw [Bool.eq_false_iff.2 (fun e => h (((rep_ofQ p.1).le_iff hx).1 e)), bite_false, e, if_neg h,
        zero_add]
      exact ih

theorem cellSJ_sound {g S0 err : ℚ} (hC : ceOK g S0 = true) {hs js : List (ℚ × ℚ)} {σ σ' : St}
    {s : ℚ} {c : Cell} {k : List (ℚ × ℚ) → Bool} (hI : len4 σ.I = true) (hσ : σ.k ≤ hs.length)
    (H : cellSJ (mkCeF g S0 err) js σ (hs.drop σ.k) s σ' c k = true) :
    cellStepJ g S0 err hs js σ s σ' c = true ∧ len4 σ'.I = true ∧ σ'.k ≤ hs.length ∧
      k (hs.drop σ'.k) = true := by
  simp only [cellSJ, cand_eq_true, (rep_ofQ c.l).eq_iff (rep_ofQ s)] at H
  obtain ⟨e, H⟩ := H
  obtain ⟨h1, hI', hle, H⟩ := stepK_sound (rep_ofQ c.l) hI hσ H
  simp only [cand_eq_true] at H
  obtain ⟨hn, H, hk⟩ := H
  refine ⟨?_, hI', hle, hk⟩
  have := cellN_sound (mkCeF_rep (err := err) hC)
    (st := { σ'.agg hs with inter := (σ'.agg hs).inter + shiftQ js c.l }) rfl
    ((rep_ofQ _).add (shiftF_rep (rep_ofQ c.l) js)) (rep_ofQ _) (c := c) (e ▸ rep_ofQ s) H
  simp only [cellStepJ, cellFastJ, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨e, h1⟩, this, noJumpF_sound (rep_ofQ c.l) (rep_ofQ c.h) hn⟩

/-! ### Walks -/

section walks
variable {α : Type} {S : St → List (ℚ × ℚ) → ℚ → St → α → (List (ℚ × ℚ) → Bool) → Bool}
  {hi : α → ℚ} {step : St → ℚ → St → α → Bool} {hs : List (ℚ × ℚ)}

/-- What a step on fractions guarantees. -/
def StepSound (S : St → List (ℚ × ℚ) → ℚ → St → α → (List (ℚ × ℚ) → Bool) → Bool)
    (step : St → ℚ → St → α → Bool) (hs : List (ℚ × ℚ)) : Prop :=
  ∀ (σ σ' : St) (s : ℚ) (c : α) (k : List (ℚ × ℚ) → Bool), len4 σ.I = true → σ.k ≤ hs.length →
    S σ (hs.drop σ.k) s σ' c k = true →
      step σ s σ' c = true ∧ len4 σ'.I = true ∧ σ'.k ≤ hs.length ∧ k (hs.drop σ'.k) = true

theorem runN_sound (hS : StepSound S step hs) : ∀ (n : ℕ) (σ : St) (s : ℚ) (ss : List St)
    (cs : List α), len4 σ.I = true → σ.k ≤ hs.length →
    runN S hi n σ (hs.drop σ.k) s ss cs = true →
    partSt step hi σ s (ss.take n) (cs.take n) (((ss.take n).getLast?).getD σ)
      ((((cs.take n).getLast?).map hi).getD s) = true
  | 0, σ, s, ss, cs, _, _, _ => by simp [partSt]
  | n + 1, σ, s, [], cs, _, _, h => by simp [runN] at h
  | n + 1, σ, s, _ :: _, [], _, _, h => by simp [runN] at h
  | n + 1, σ, s, σ' :: ss, c :: cs, hI, hk, h => by
    have h' : S σ (hs.drop σ.k) s σ' c (fun Q' => runN S hi n σ' Q' (hi c) ss cs) = true := h
    obtain ⟨h1, h2, h3, h4⟩ := hS _ _ _ _ _ hI hk h'
    have ih := runN_sound hS n σ' (hi c) ss cs h2 h3 h4
    simp only [List.take_succ_cons, partSt, h1, Bool.true_and, List.getLast?_cons,
      Option.getD_some, Option.map_some]
    rw [Option.getD_map] at ih
    exact ih

theorem endR_sound (hS : StepSound S step hs) {last : St → ℚ → St → α → Bool}
    {lastOK : List (ℚ × ℚ) → Bool}
    (hlast : ∀ σ s σ' c, step σ s σ' c = true → hi c = 2 → σ'.k ≤ hs.length →
      lastOK (hs.drop σ'.k) = true → last σ s σ' c = true) :
    ∀ (cs : List α) (σ : St) (s : ℚ) (ss : List St), len4 σ.I = true → σ.k ≤ hs.length →
      endR S hi lastOK cs σ (hs.drop σ.k) s ss = true → closedSt step hi last σ s ss cs = true
  | [], σ, s, ss, _, _, h => by simp [endR] at h
  | c :: cs, σ, s, [], _, _, h => by simp [endR] at h
  | c :: cs, σ, s, σ' :: ss, hI, hk, h => by
    have h' : S σ (hs.drop σ.k) s σ' c (fun Q' => bite (isNilR cs)
        (isNilR ss &&& lastOK Q' &&& (ofQ (hi c)).eq ⟨2, 0, 1⟩)
        (endR S hi lastOK cs σ' Q' (hi c) ss)) = true := h
    obtain ⟨h1, h2, h3, h4⟩ := hS _ _ _ _ _ hI hk h'
    cases cs with
    | nil =>
      simp only [isNilR, bite_true, cand_eq_true, (rep_ofQ (hi c)).eq_iff rep_two] at h4
      obtain ⟨e1, e2, e3⟩ := h4
      cases ss with
      | nil => exact hlast _ _ _ _ h1 e3 h3 e2
      | cons a l => simp at e1
    | cons c' cs =>
      have ih := endR_sound hS hlast (c' :: cs) σ' (hi c) ss h2 h3 h4
      simp only [closedSt, h1, ih, Bool.and_self]

theorem dropK_sound {n : ℕ} {hs : List (ℚ × ℚ)} {k : List (ℚ × ℚ) → Bool}
    (h : dropK n hs k = true) : n ≤ hs.length ∧ k (hs.drop n) = true := by
  cases n with
  | zero => exact ⟨Nat.zero_le _, h⟩
  | succ j =>
    have h' : (List.rec false (fun _ Q _ => k Q) (dropR j hs) : Bool) = true := h
    rw [dropR_eq] at h'
    rcases e : hs.drop j with _ | ⟨a, Q⟩
    · rw [e] at h'; simp at h'
    · rw [e] at h'
      have h1 : hs.drop (j + 1) = Q := by rw [← List.drop_drop, e]; rfl
      have h2 : j < hs.length := by
        by_contra hc
        rw [List.drop_eq_nil_of_le (not_lt.1 hc)] at e; simp at e
      exact ⟨h2, by rw [h1]; exact h'⟩

theorem take_drop_last {β : Type} : ∀ (m : ℕ) (l : List β) (a : β) (r : List β),
    l.drop m = a :: r → (l.take (m + 1)).getLast? = some a ∧ l.drop (m + 1) = r
  | _, [], a, r, h => by simp at h
  | 0, b :: l, a, r, h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    simp [h.1, h.2]
  | m + 1, b :: l, a, r, h => by
    obtain ⟨h1, h2⟩ := take_drop_last m l a r (by simpa using h)
    refine ⟨?_, by simpa using h2⟩
    rw [List.take_succ_cons, List.getLast?_cons, h1]; rfl

theorem len4_init (A B : ℚ) : len4 (St.init A B).I = true := rfl

theorem startN_sound {k : St → List (ℚ × ℚ) → ℚ → List St → List α → Bool} {A B : ℚ} {m : ℕ}
    {ss : List St} {cs : List α} (h : startN hi hs m (St.init A B) ss cs k = true) :
    len4 (WS.adv hi m ⟨St.init A B, 0, ss, cs⟩).σ.I = true ∧
    (WS.adv hi m ⟨St.init A B, 0, ss, cs⟩).σ.k ≤ hs.length ∧
    k (WS.adv hi m ⟨St.init A B, 0, ss, cs⟩).σ (hs.drop (WS.adv hi m ⟨St.init A B, 0, ss, cs⟩).σ.k)
      (WS.adv hi m ⟨St.init A B, 0, ss, cs⟩).s (WS.adv hi m ⟨St.init A B, 0, ss, cs⟩).ss
      (WS.adv hi m ⟨St.init A B, 0, ss, cs⟩).cs = true := by
  cases m with
  | zero =>
    have h' : (len4 (St.init A B).I &&& dropK (St.init A B).k hs
        (fun Q => k (St.init A B) Q 0 ss cs)) = true := h
    rw [cand_eq_true] at h'
    exact ⟨h'.1, dropK_sound h'.2⟩
  | succ m =>
    have h' : (List.rec false (fun σ' ss' _ => List.rec false (fun c cs' _ =>
        len4 σ'.I &&& dropK σ'.k hs (fun Q => k σ' Q (hi c) ss' cs')) (dropR m cs))
          (dropR m ss) : Bool) = true := h
    rw [dropR_eq, dropR_eq] at h'
    rcases e1 : ss.drop m with _ | ⟨σ', ss'⟩
    · rw [e1] at h'; simp at h'
    rcases e2 : cs.drop m with _ | ⟨c, cs'⟩
    · rw [e1, e2] at h'; simp at h'
    rw [e1, e2] at h'
    obtain ⟨a1, a2⟩ := take_drop_last m ss σ' ss' e1
    obtain ⟨b1, b2⟩ := take_drop_last m cs c cs' e2
    have h'' : (len4 σ'.I &&& dropK σ'.k hs (fun Q => k σ' Q (hi c) ss' cs')) = true := h'
    rw [cand_eq_true] at h''
    simp only [WS.adv, a1, a2, b1, b2, Option.getD_some, Option.map_some]
    exact ⟨h''.1, dropK_sound h''.2⟩

end walks

/-! ### Chunks -/

section chunks

theorem cellChunk_of_nat {c : Cert} {ss : List St} {n k : ℕ} (h : cellChunkN c ss n k = true) :
    cellChunk c ss n k = true := by
  rw [cellChunkN, cand_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := startN_sound h.2
  exact runN_sound (fun _ _ _ _ _ a b d => cellS_sound h.1 a b d) n _ _ _ _ h1 h2 h3

theorem cellRest_of_nat {c : Cert} {ss : List St} {n k : ℕ} (h : cellRestN c ss n k = true) :
    cellRest c ss n k = true := by
  rw [cellRestN, cand_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := startN_sound h.2
  refine endR_sound (fun _ _ _ _ _ a b d => cellS_sound h.1 a b d) ?_ _ _ _ _ h1 h2 h3
  intro σ s σ' c' h1 h2 _ _
  simp only [cellStep, Bool.and_eq_true] at h1
  simp only [cellLast, h1, h2, decide_true, Bool.and_self]

theorem pieceChunk_of_nat {c : Cert} {ss : List St} {n k : ℕ} (h : pieceChunkN c ss n k = true) :
    pieceChunk c ss n k = true := by
  rw [pieceChunkN, cand_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := startN_sound h.2
  exact runN_sound (hs := c.prof.hs) (fun _ _ _ _ _ a b d => pieceS_sound h.1 a b d) n _ _ _ _
    h1 h2 h3

theorem pieceRest_of_nat {c : Cert} {ss : List St} {n k : ℕ} (h : pieceRestN c ss n k = true) :
    pieceRest c ss n k = true := by
  rw [pieceRestN, cand_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := startN_sound h.2
  refine endR_sound (hs := c.prof.hs) (fun _ _ _ _ _ a b d => pieceS_sound h.1 a b d) ?_ _ _ _ _
    h1 h2 h3
  intro σ s σ' c' h1 h2 h3 h4
  have hk : σ'.k = c.prof.hs.length :=
    le_antisymm h3 (List.drop_eq_nil_iff.1 (isNilR_iff.1 h4))
  simp only [pieceStep, Bool.and_eq_true] at h1
  simp only [pieceLast, h1, h2, hk, decide_true, Bool.and_self]

theorem cellChunkJ_of_nat {c : CertJ} {ss : List St} {n k : ℕ} (h : cellChunkJN c ss n k = true) :
    cellChunkJ c ss n k = true := by
  rw [cellChunkJN, cand_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := startN_sound h.2
  exact runN_sound (fun _ _ _ _ _ a b d => cellSJ_sound h.1 a b d) n _ _ _ _ h1 h2 h3

theorem cellRestJ_of_nat {c : CertJ} {ss : List St} {n k : ℕ} (h : cellRestJN c ss n k = true) :
    cellRestJ c ss n k = true := by
  rw [cellRestJN, cand_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := startN_sound h.2
  refine endR_sound (fun _ _ _ _ _ a b d => cellSJ_sound h.1 a b d) ?_ _ _ _ _ h1 h2 h3
  intro σ s σ' c' h1 h2 _ _
  simp only [cellStepJ, Bool.and_eq_true] at h1
  simp only [cellLastJ, h1, h2, decide_true, Bool.and_self]

theorem pieceChunkJ_of_nat {c : CertJ} {ss : List St} {n k : ℕ}
    (h : pieceChunkJN c ss n k = true) : pieceChunkJ c ss n k = true := by
  rw [pieceChunkJN, cand_eq_true, cand_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := startN_sound h.2.2
  exact runN_sound (hs := c.prof.hs) (fun _ _ _ _ _ a b d => pieceSJ_sound h.1 h.2.1 a b d) n
    _ _ _ _ h1 h2 h3

theorem pieceRestJ_of_nat {c : CertJ} {ss : List St} {n k : ℕ}
    (h : pieceRestJN c ss n k = true) : pieceRestJ c ss n k = true := by
  rw [pieceRestJN, cand_eq_true, cand_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := startN_sound h.2.2
  refine endR_sound (hs := c.prof.hs)
    (fun _ _ _ _ _ a b d => pieceSJ_sound h.1 h.2.1 a b d) ?_ _ _ _ _ h1 h2 h3
  intro σ s σ' c' h1 h2 h3 h4
  have hk : σ'.k = c.prof.hs.length :=
    le_antisymm h3 (List.drop_eq_nil_iff.1 (isNilR_iff.1 h4))
  simp only [pieceStepJ, Bool.and_eq_true] at h1
  simp only [pieceLastJ, h1, h2, hk, decide_true, Bool.and_self]

end chunks

end PoissonReserve.Paper1
