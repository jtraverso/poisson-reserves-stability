module

public import Init

@[expose] public section

namespace PoissonReserve.Paper1

/-- Prices over a ring; `qh` is half the price of a reciprocal pair. -/
structure PriceR (R : Type _) where
  (d u p v0 v1 w qh vB t : R)

namespace Round

/-- `⌈a b / S⌉`. -/
def mulU (S a b : Nat) : Nat := (a * b + S - 1) / S

/-- `a^n` at scale `S`, rounded up at every product. -/
def powU (S a : Nat) : Nat → Nat
  | 0 => S
  | n + 1 => mulU S (powU S a n) a

end Round

end PoissonReserve.Paper1
