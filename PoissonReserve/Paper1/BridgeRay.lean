module

public import PoissonReserve.Paper1.PriceCapacities
public import PoissonReserve.Paper1.SupportGeometry

/-!
# P6: capacities of a network from its counts (bridge reader, part 1)

For the finite bridge a network is read through three integers: the branch blocks `B`, the blocks
in reciprocal pairs `Q` and its size `r = |E|`. They satisfy (`counts_le`)

`r ≤ 2s`, `r + 2B ≤ 3s`, `r + B + Q ≤ 3s`,

so `r ≤ rmax s B Q`. A certified price with `w, t ≥ 0` then gives the capacity
`d s + w · rmax + (u - w) |A| + qh Q + vB B` at every pinned set `A` (`capacity_of_counts`):
the size enters only through the monotone term `w r`, so no enumeration over `r` is needed.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- Largest size allowed by the counts. -/
def rmax (s b q : ℕ) : ℕ := min (2 * s) (min (3 * s - 2 * b) (3 * s - b - q))

theorem card_le_two_mul (net : RedirectionIncidence E B) :
    Fintype.card E ≤ 2 * Fintype.card B := by
  have h1 := outgoing_card_sum net Finset.univ
  have h4 : (∑ b, (outgoingEdges net.source Finset.univ b).card) ≤ ∑ _b : B, 2 :=
    Finset.sum_le_sum fun b _ => block_out_le net b
  rw [h1] at h4
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
  simpa [Finset.card_univ, mul_comm] using h4

theorem two_branch_le_shared (net : RedirectionIncidence E B) :
    2 * (branchBlocks net).card ≤ (sharedEdges net).card := by
  rw [← sharedOut_sum]
  calc 2 * (branchBlocks net).card = ∑ b ∈ branchBlocks net, (sharedOut net b).card := by
        have h : ∀ b ∈ branchBlocks net, (sharedOut net b).card = 2 :=
          fun b hb => (Finset.mem_filter.1 hb).2
        rw [Finset.sum_congr rfl h]
        simp [mul_comm]
    _ ≤ ∑ b, (sharedOut net b).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- The size is at most `rmax` of the counts. -/
theorem card_le_rmax (net : RedirectionIncidence E B) :
    Fintype.card E ≤
      rmax (Fintype.card B) (branchBlocks net).card (reciprocalBlocks net).card := by
  have h1 := card_le_two_mul net
  have h2 := rank_add_shared_le net
  have h3 := two_branch_le_shared net
  have h4 := branch_add_reciprocal_le net
  unfold rmax
  omega

/-- Capacity line of a price on the counts. -/
def countLine (π : PriceR ℝ) (s b q r a : ℕ) : ℝ :=
  π.d * s + π.w * r + (π.u - π.w) * a + π.qh * q + π.vB * b

theorem lineValue_le_countLine (net : RedirectionIncidence E B) (π : PriceR ℝ) (A : Finset E)
    (hw : 0 ≤ π.w) (ht : 0 ≤ π.t) :
    lineValue net π A ≤ countLine π (Fintype.card B) (branchBlocks net).card
      (reciprocalBlocks net).card
      (rmax (Fintype.card B) (branchBlocks net).card (reciprocalBlocks net).card) A.card := by
  have hr : (Fintype.card E : ℝ) ≤
      rmax (Fintype.card B) (branchBlocks net).card (reciprocalBlocks net).card := by
    exact_mod_cast card_le_rmax net
  have hp : (0 : ℝ) ≤ ((A.filter fun e => net.requester e = none).card : ℝ) := Nat.cast_nonneg _
  unfold lineValue countLine
  nlinarith [mul_le_mul_of_nonneg_left hr hw, mul_nonneg ht hp]

/-- A price of the `h ≤ 1` catalogue with `w, t ≥ 0` gives a capacity from the counts. -/
theorem capacity_of_counts (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (q : ℕ × PriceR ℤ) (hq : q ∈ Prices.linesOne) (hw : 0 ≤ (q.2.real q.1).w)
    (ht : 0 ≤ (q.2.real q.1).t) (A : Finset E) (K : ℝ) (hK : 0 < K)
    (hl : countLine (q.2.real q.1) (Fintype.card B) (branchBlocks net).card
      (reciprocalBlocks net).card
      (rmax (Fintype.card B) (branchBlocks net).card (reciprocalBlocks net).card) A.card ≤ K) :
    Capacity (topologyArray net (blockMu false net) h) A K :=
  capacity_linesOne net h h0 h1 q hq A K hK ((lineValue_le_countLine net _ A hw ht).trans hl)

end PoissonReserve.Paper1
