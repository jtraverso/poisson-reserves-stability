module

public import PoissonReserve.Paper1.RayNumerics

/-!
# P6: the integer checker of the bridge rays

`kLoop` walks the depths `a = 0, …, r-2` of one count domain `(B, Q)` with rank bound `r`.
At depth `a` the run list names a certified line; its capacity numerator
`d s + w r + (u - w) a + qh Q + vB B` (over `D²`) must be at least `D²`, the line must have
`w, t ≥ 0`, and the rounded ratio `ρ_a` enters the chain `(step, val)`. Where `pw[a]` is
nonzero (degree `j = a + 2` read by this profile) the check is `val · pw[a] ≤ S`.
-/

@[expose] public section


namespace PoissonReserve.Paper1.RayCert
open Round

def SC : Nat := 10 ^ 24
def GN : Nat := 1147
def GD : Nat := 12500

/-- `⌈S (1 - q/p) / r_a⌉` with `r_a = (GD s - GN (a+1)) / (GD s - GN a)`. -/
def rhoN (s a p q : Nat) : Nat :=
  ((p - q) * (GD * s - GN * a) * SC + p * (GD * s - GN * (a + 1)) - 1) /
    (p * (GD * s - GN * (a + 1)))

/-- Capacity numerator of a line on the counts. -/
def lineNum (L : Nat × PriceR Int) (s b q r a : Nat) : Int :=
  L.2.d * s + L.2.w * r + (L.2.u - L.2.w) * a + L.2.qh * q + L.2.vB * b

def dflt : Nat × PriceR Int := (0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩)

/-- A line is admissible at depth `a` if its capacity is at least one and `w, t ≥ 0`. -/
def lineGood (L : Nat × PriceR Int) (s b q r a : Nat) : Bool :=
  decide (((L.1 ^ 2 : Nat) : Int) ≤ lineNum L s b q r a) && decide (0 ≤ L.2.w) && decide (0 ≤ L.2.t) &&
    decide (0 < L.1)

/-- The smallest admissible capacity `(p, q)` (value `p/q`) among the lines, starting from `cur`. -/
def kMin (s b q r a : Nat) : List (Nat × PriceR Int) → Nat × Nat → Nat × Nat
  | [], cur => cur
  | L :: rest, cur =>
    if lineGood L s b q r a ∧ (cur.2 = 0 ∨ (lineNum L s b q r a).toNat * cur.2 < cur.1 * L.1 ^ 2) then
      kMin s b q r a rest ((lineNum L s b q r a).toNat, L.1 ^ 2)
    else kMin s b q r a rest cur

/-- Depth loop for a capacity function `kf a = (p, q)` (value `p/q`); `pw` is consumed from
depth `a` on. -/
def kLoop (kf : Nat → Nat × Nat) (s r : Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | c :: pw, a, st, val =>
    if r < a + 2 then true else
    decide (0 < (kf a).2) && decide ((kf a).2 ≤ (kf a).1) && decide (GN * (a + 1) < GD * s) &&
      ((c == 0 || decide (mulU SC (mulU SC val (mulU SC st (rhoN s a (kf a).1 (kf a).2))) c ≤ SC)) &&
        kLoop kf s r pw (a + 1) (mulU SC st (rhoN s a (kf a).1 (kf a).2))
          (mulU SC val (mulU SC st (rhoN s a (kf a).1 (kf a).2))))

def rmaxN (s b q : Nat) : Nat := min (2 * s) (min (3 * s - 2 * b) (3 * s - b - q))

def domOk (lines : List (Nat × PriceR Int)) (pw : List Nat) (s b q : Nat) (idx : List Nat) : Bool :=
  kLoop (fun a => kMin s b q (rmaxN s b q) a (idx.map fun i => lines.getD i dflt) (0, 0)) s
    (rmaxN s b q) pw 0 SC SC

def colsOk (lines : List (Nat × PriceR Int)) (pw : List Nat) (s b : Nat) : Nat → List (List Nat) → Bool
  | q, [] => decide (s < q)
  | q, r :: rest => domOk lines pw s b q r && colsOk lines pw s b (q + 1) rest

def rowsOk (lines : List (Nat × PriceR Int)) (pw : List Nat) (s : Nat) : Nat → List (List (List Nat)) → Bool
  | b, [] => decide (3 * s < 4 * b)
  | b, row :: rest => colsOk lines pw s b 0 row && rowsOk lines pw s (b + 1) rest

def oA : Nat := 46476049083750000
def oB : Nat := 3470769000000000
def oD : Nat := 62100000
def rA : Nat := 80265185000000
def rD : Nat := 2900000

/-- Capacity of the original profile at depth `a`: R025's cap, or the `D0` root at `a = 0`. -/
def kfO (s a : Nat) : Nat × Nat :=
  if a = 0 ∧ rA * s * oD ^ 2 < oA * s * rD ^ 2 then (rA * s, rD ^ 2) else (oA * s - oB * a, oD ^ 2)

/-- `1584 d³ bankLoss d j`. -/
def bankNum (d j : Nat) : Nat := 591 * d + 2530 * (j - 1) + 1760

def bankOk (d j P : Nat) : Bool :=
  decide (bankNum d j < 1584 * d ^ 3) &&
    decide ((1584 * d ^ 3) ^ j * SC ≤ P * (1584 * d ^ 3 - bankNum d j) ^ j)

/-- The size check. -/
def sizeOk (lines : List (Nat × PriceR Int)) (s : Nat) (cert : List (List (List Nat)))
    (pwW pwO dR : List Nat) : Bool :=
  decide (pwW.length = 2 * s - 1) && decide (pwO.length = 2 * s - 1) &&
    decide (dR.length = 2 * s - 1) &&
    (List.range (2 * s - 1)).all (fun k =>
      decide (13 ≤ dR.getD k 0) && decide (2 * (k + 2) ≤ dR.getD k 0 + 1) &&
        ((pwW.getD k 0 != 0 && bankOk (dR.getD k 0) (k + 2) (pwW.getD k 0)) ||
          (pwO.getD k 0 != 0 && bankOk (dR.getD k 0) (k + 2) (pwO.getD k 0)))) &&
    rowsOk lines pwW s 0 cert && kLoop (kfO s) s (2 * s) pwO 0 SC SC

end PoissonReserve.Paper1.RayCert
