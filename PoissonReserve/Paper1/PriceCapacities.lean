module

public import PoissonReserve.Paper1.LocalCapacity
public import PoissonReserve.Paper1.Prices.Lines

/-!
# P3: the capacity lines of the atlas

Every archived price is certified by the kernel. Its line
`(d + 2w) s + (u - w) a + v_Q Q + v_B B - w Δ - τ p(A)`, with `Δ = 2s - r`, is a capacity of the
topology tensor for every network and every time of its window.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- Value of the line of a price on a network and a pinned set. -/
def lineValue (net : RedirectionIncidence E B) (π : PriceR ℝ) (A : Finset E) : ℝ :=
  π.d * Fintype.card B + π.w * Fintype.card E + (π.u - π.w) * A.card +
    π.qh * (reciprocalBlocks net).card + π.vB * (branchBlocks net).card -
    π.t * ((A.filter fun e => net.requester e = none).card : ℝ)

theorem window_capacity (net : RedirectionIncidence E B) (t h : ℝ) (h0 : 0 ≤ h) (hh : h ≤ t)
    (t1 : t ≤ 1) (X : ℚ) (hX : (X : ℝ) = timeX t) (hX1 : X ≤ 1/4) (π : PriceR ℝ)
    (hπ : ∃ H, LocalOk false X H π) (A : Finset E) (K : ℝ) (hK : 0 < K) (hl : lineValue net π A ≤ K) :
    Capacity (topologyArray net (blockMu false net) h) A K := by
  obtain ⟨H, hH⟩ := hπ
  exact capacity_of_localOk net h h0 (hh.trans t1) X (by rw [hX]; exact timeX_mono h0 hh) hX1 H π hH
    A K hK hl

/-- All prices at `h ≤ 1`. -/
theorem capacity_linesOne (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (q : ℕ × PriceR ℤ) (hq : q ∈ Prices.linesOne) (A : Finset E) (K : ℝ) (hK : 0 < K)
    (hl : lineValue net (q.2.real q.1) A ≤ K) :
    Capacity (topologyArray net (blockMu false net) h) A K :=
  window_capacity net 1 h h0 h1 le_rfl (1/4) (by norm_num [timeX]) le_rfl _
    (Prices.linesOne_ok q hq) A K hK hl

theorem capacity_linesT95 (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 19/20)
    (q : ℕ × PriceR ℤ) (hq : q ∈ Prices.linesT95) (A : Finset E) (K : ℝ) (hK : 0 < K)
    (hl : lineValue net (q.2.real q.1) A ≤ K) :
    Capacity (topologyArray net (blockMu false net) h) A K :=
  window_capacity net (19/20) h h0 h1 (by norm_num) (19/79) (by norm_num [timeX]) (by norm_num) _
    (Prices.linesT95_ok q hq) A K hK hl

theorem capacity_linesT97 (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (h1 : h ≤ 97/100) (q : ℕ × PriceR ℤ) (hq : q ∈ Prices.linesT97) (A : Finset E) (K : ℝ)
    (hK : 0 < K) (hl : lineValue net (q.2.real q.1) A ≤ K) :
    Capacity (topologyArray net (blockMu false net) h) A K :=
  window_capacity net (97/100) h h0 h1 (by norm_num) (97/397) (by norm_num [timeX]) (by norm_num) _
    (Prices.linesT97_ok q hq) A K hK hl

theorem capacity_linesT98 (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 49/50)
    (q : ℕ × PriceR ℤ) (hq : q ∈ Prices.linesT98) (A : Finset E) (K : ℝ) (hK : 0 < K)
    (hl : lineValue net (q.2.real q.1) A ≤ K) :
    Capacity (topologyArray net (blockMu false net) h) A K :=
  window_capacity net (49/50) h h0 h1 (by norm_num) (49/199) (by norm_num [timeX]) (by norm_num) _
    (Prices.linesT98_ok q hq) A K hK hl

end PoissonReserve.Paper1
