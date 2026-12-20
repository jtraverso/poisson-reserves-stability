module

public import PoissonReserve.Paper1.PriceCapacities
public import PoissonReserve.Paper1.SupportGeometry

/-!
# P4: a price line as a per-block capacity line on a density box

For a price with `w, τ ≥ 0` the line value `d s + w r + (u - w) a + q_h Q + v_B B - τ p(A)` is at
most `s (d + 2w + (u - w) a/s + max(q_h q_l, q_h q_h') + max(v_B b_l, v_B b_h))` whenever the
densities `Q/s`, `B/s` lie in the box; `r ≤ 2s` comes from `support_domain`.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem lineValue_le_box (net : RedirectionIncidence E B) (π : PriceR ℝ) (A : Finset E)
    (hw : 0 ≤ π.w) (hτ : 0 ≤ π.t) (hs : 0 < (Fintype.card B : ℝ))
    {ql qh bl bh : ℝ}
    (hq1 : ql ≤ ((reciprocalBlocks net).card : ℝ) / Fintype.card B)
    (hq2 : ((reciprocalBlocks net).card : ℝ) / Fintype.card B ≤ qh)
    (hb1 : bl ≤ ((branchBlocks net).card : ℝ) / Fintype.card B)
    (hb2 : ((branchBlocks net).card : ℝ) / Fintype.card B ≤ bh) :
    lineValue net π A ≤ (Fintype.card B : ℝ) *
      ((π.d + 2 * π.w) + (π.u - π.w) * ((A.card : ℝ) / Fintype.card B) +
        max (π.qh * ql) (π.qh * qh) + max (π.vB * bl) (π.vB * bh)) := by
  set s : ℝ := (Fintype.card B : ℝ) with hsdef
  obtain ⟨_, _, hr, _, _⟩ := support_domain net
  have hr' : (Fintype.card E : ℝ) ≤ 2 * s := by rw [hsdef]; exact_mod_cast hr
  set qd : ℝ := ((reciprocalBlocks net).card : ℝ) / s with hqd
  set bd : ℝ := ((branchBlocks net).card : ℝ) / s with hbd
  have hQ : ((reciprocalBlocks net).card : ℝ) = s * qd := by rw [hqd, mul_div_cancel₀ _ hs.ne']
  have hB : ((branchBlocks net).card : ℝ) = s * bd := by rw [hbd, mul_div_cancel₀ _ hs.ne']
  have hmq : π.qh * qd ≤ max (π.qh * ql) (π.qh * qh) := by
    rcases le_total 0 π.qh with h | h
    · exact (mul_le_mul_of_nonneg_left hq2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hq1 h).trans (le_max_left _ _)
  have hmb : π.vB * bd ≤ max (π.vB * bl) (π.vB * bh) := by
    rcases le_total 0 π.vB with h | h
    · exact (mul_le_mul_of_nonneg_left hb2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hb1 h).trans (le_max_left _ _)
  have hp : 0 ≤ π.t * (((A.filter fun e => net.requester e = none).card : ℕ) : ℝ) :=
    mul_nonneg hτ (Nat.cast_nonneg _)
  unfold lineValue
  rw [hQ, hB]
  have hwr : π.w * (Fintype.card E : ℝ) ≤ π.w * (2 * s) := mul_le_mul_of_nonneg_left hr' hw
  have e : s * ((π.d + 2 * π.w) + (π.u - π.w) * ((A.card : ℝ) / s) +
        max (π.qh * ql) (π.qh * qh) + max (π.vB * bl) (π.vB * bh)) =
      π.d * s + π.w * (2 * s) + (π.u - π.w) * A.card +
        s * max (π.qh * ql) (π.qh * qh) + s * max (π.vB * bl) (π.vB * bh) := by
    have : s * ((π.u - π.w) * ((A.card : ℝ) / s)) = (π.u - π.w) * A.card := by
      rw [mul_comm s, mul_assoc, div_mul_cancel₀ _ hs.ne']
    linear_combination this
  rw [e]
  have h1 : π.qh * (s * qd) ≤ s * max (π.qh * ql) (π.qh * qh) := by
    nlinarith [mul_le_mul_of_nonneg_left hmq hs.le]
  have h2 : π.vB * (s * bd) ≤ s * max (π.vB * bl) (π.vB * bh) := by
    nlinarith [mul_le_mul_of_nonneg_left hmb hs.le]
  linarith

end PoissonReserve.Paper1
