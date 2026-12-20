module

public import PoissonReserve.Paper1.BridgeRound
public import PoissonReserve.Paper1.LocalCatalogue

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

def SC : ℕ := 10 ^ 24
def GN : ℕ := 1147
def GD : ℕ := 12500

/-- `⌈S (1 - q/p) / r_a⌉` with `r_a = (GD s - GN (a+1)) / (GD s - GN a)`. -/
def rhoN (s a p q : ℕ) : ℕ :=
  ((p - q) * (GD * s - GN * a) * SC + p * (GD * s - GN * (a + 1)) - 1) /
    (p * (GD * s - GN * (a + 1)))

/-- Capacity numerator of a line on the counts. -/
def lineNum (L : ℕ × PriceR ℤ) (s b q r a : ℕ) : ℤ :=
  L.2.d * s + L.2.w * r + (L.2.u - L.2.w) * a + L.2.qh * q + L.2.vB * b

def dflt : ℕ × PriceR ℤ := (0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩)

/-- A line is admissible at depth `a` if its capacity is at least one and `w, t ≥ 0`. -/
def lineGood (L : ℕ × PriceR ℤ) (s b q r a : ℕ) : Bool :=
  decide (((L.1 ^ 2 : ℕ) : ℤ) ≤ lineNum L s b q r a) && decide (0 ≤ L.2.w) && decide (0 ≤ L.2.t) &&
    decide (0 < L.1)

/-- The smallest admissible capacity `(p, q)` (value `p/q`) among the lines, starting from `cur`. -/
def kMin (s b q r a : ℕ) : List (ℕ × PriceR ℤ) → ℕ × ℕ → ℕ × ℕ
  | [], cur => cur
  | L :: rest, cur =>
    if lineGood L s b q r a ∧ (cur.2 = 0 ∨ (lineNum L s b q r a).toNat * cur.2 < cur.1 * L.1 ^ 2) then
      kMin s b q r a rest ((lineNum L s b q r a).toNat, L.1 ^ 2)
    else kMin s b q r a rest cur

/-- Depth loop for a capacity function `kf a = (p, q)` (value `p/q`); `pw` is consumed from
depth `a` on. -/
def kLoop (kf : ℕ → ℕ × ℕ) (s r : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | c :: pw, a, st, val =>
    if r < a + 2 then true else
    decide (0 < (kf a).2) && decide ((kf a).2 ≤ (kf a).1) && decide (GN * (a + 1) < GD * s) &&
      ((c == 0 || decide (mulU SC (mulU SC val (mulU SC st (rhoN s a (kf a).1 (kf a).2))) c ≤ SC)) &&
        kLoop kf s r pw (a + 1) (mulU SC st (rhoN s a (kf a).1 (kf a).2))
          (mulU SC val (mulU SC st (rhoN s a (kf a).1 (kf a).2))))

def rmaxN (s b q : ℕ) : ℕ := min (2 * s) (min (3 * s - 2 * b) (3 * s - b - q))

def domOk (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s b q : ℕ) (idx : List ℕ) : Bool :=
  kLoop (fun a => kMin s b q (rmaxN s b q) a (idx.map fun i => lines.getD i dflt) (0, 0)) s
    (rmaxN s b q) pw 0 SC SC

def colsOk (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s b : ℕ) : ℕ → List (List ℕ) → Bool
  | q, [] => decide (s < q)
  | q, r :: rest => domOk lines pw s b q r && colsOk lines pw s b (q + 1) rest

def rowsOk (lines : List (ℕ × PriceR ℤ)) (pw : List ℕ) (s : ℕ) : ℕ → List (List (List ℕ)) → Bool
  | b, [] => decide (3 * s < 4 * b)
  | b, row :: rest => colsOk lines pw s b 0 row && rowsOk lines pw s (b + 1) rest

end PoissonReserve.Paper1.RayCert
