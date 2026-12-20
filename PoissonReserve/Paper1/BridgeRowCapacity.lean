module

public import PoissonReserve.Paper1.LocalCapacity
public import PoissonReserve.Paper1.LocalSound

/-!
# P6: capacities from a certified row without edge, reciprocal or branch prices

For a row whose prices have `w = qh = vB = t = 0`, the capacity line of a pinned set `A` is just
`d s + u |A|`.  The roots of the finite bridge (`A = ∅`, capacity `d s`) and R025's sharp cap for
the original tensor are rows of this kind.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem capacity_of_plain_row {o : Bool} (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (x : ℚ) (hx : timeX h ≤ x) (hx1 : x ≤ 1/4) (R : RowN) (C : ℕ)
    (P : List (PriceR ℤ)) (Ts : List Tree) (Vs : List ℕ) (hT : tableOk o x Ts = true)
    (hr : rowOk o x R C P Ts Vs = true) (π : PriceR ℤ) (hπ : π ∈ P) (hw : π.w = 0)
    (hq : π.qh = 0) (hb : π.vB = 0) (ht : π.t = 0) (A : Finset E) (K : ℝ) (hK : 0 < K)
    (hl : (π.d : ℝ) / (R.D : ℝ) ^ 2 * Fintype.card B + (π.u : ℝ) / (R.D : ℝ) ^ 2 * A.card ≤ K) :
    Capacity (topologyArray net (blockMu o net) h) A K := by
  refine capacity_of_localOk net h h0 h1 x hx hx1 R.H (π.real R.D)
    (localOk_of_row x R C P Ts Vs hT hr π hπ) A K hK ?_
  simp only [PriceR.real, hw, hq, hb, ht, Int.cast_zero, zero_div, zero_mul, sub_zero, add_zero]
  linarith

/-- The unpinned case used by the bridge roots. -/
theorem root_capacity_of_row {o : Bool} (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (x : ℚ) (hx : timeX h ≤ x) (hx1 : x ≤ 1/4) (R : RowN) (C : ℕ)
    (P : List (PriceR ℤ)) (Ts : List Tree) (Vs : List ℕ) (hT : tableOk o x Ts = true)
    (hr : rowOk o x R C P Ts Vs = true) (π : PriceR ℤ) (hπ : π ∈ P) (hw : π.w = 0)
    (hq : π.qh = 0) (hb : π.vB = 0) (ht : π.t = 0) (K : ℝ) (hK : 0 < K)
    (hl : (π.d : ℝ) / (R.D : ℝ) ^ 2 * Fintype.card B ≤ K) :
    Capacity (topologyArray net (blockMu o net) h) ∅ K :=
  capacity_of_plain_row net h h0 h1 x hx hx1 R C P Ts Vs hT hr π hπ hw hq hb ht ∅ K hK
    (by simpa using hl)

end PoissonReserve.Paper1
