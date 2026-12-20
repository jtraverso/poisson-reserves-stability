module

public import PoissonReserve.DegreeTwoRedirection


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

def normalizedBlockFactor (k l : ℕ) (h : ℝ) : ℝ :=
  blockFactor k l h * 3^k / (1+h/3)^l

omit [Fintype E] [DecidableEq E] in
theorem outgoing_card_sum (net : RedirectionIncidence E B) (A : Finset E) :
    (∑ b, (outgoingEdges net.source A b).card) = A.card := by
  simpa [outgoingEdges] using Finset.sum_card_fiberwise_eq_card_filter A Finset.univ net.source

omit [Fintype E] [DecidableEq E] in
theorem incoming_private_card_sum (net : RedirectionIncidence E B) (A : Finset E) :
    (A.filter (fun e => net.requester e = none)).card +
      (∑ b, (incomingEdges net.requester A b).card) = A.card := by
  have hf := Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset (Option B)) net.requester
  simpa [incomingEdges, Fintype.sum_option] using hf

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem privateMultiplier_prod (net : RedirectionIncidence E B) (h : ℝ) (A : Finset E) :
    (∏ e ∈ A, privateMultiplier net h e) =
      (1+h/3)^(A.filter (fun e => net.requester e = none)).card := by
  have hid (e : E) : privateMultiplier net h e = if net.requester e = none then 1+h/3 else 1 := by
    cases he : net.requester e <;> simp [privateMultiplier, he]
  simp_rw [hid]
  rw [Finset.prod_ite]
  simp

theorem redirectionInclusion_normalized (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (A : Finset E) :
    redirectionInclusion net h A = ((3+h)/18)^A.card *
      ∏ b, normalizedBlockFactor (outgoingEdges net.source A b).card
        (incomingEdges net.requester A b).card h := by
  rw [redirectionInclusion_factorization]
  unfold inclusionPrefactor normalizedBlockFactor
  rw [privateMultiplier_prod]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rw [outgoing_card_sum]
  have ht : 1+h/3 ≠ 0 := by positivity
  have hs := incoming_private_card_sum net A
  have hp : ((3+h)/18 : ℝ) = (1+h/3)/6 := by ring
  rw [hp]
  simp only [div_pow, one_pow]
  have hc : (1+h/3)^A.card =
      (1+h/3)^(A.filter (fun e => net.requester e = none)).card *
        (1+h/3)^(∑ b, (incomingEdges net.requester A b).card) := by
    rw [← pow_add, hs]
  rw [hc]
  field_simp
  have h6 : (6 : ℝ)^A.card = 2^A.card*3^A.card := by rw [← mul_pow]; norm_num
  rw [h6]
  ring

theorem normalizedBlockFactor_nonneg (k l : ℕ) (h : ℝ) (hk : k ≤ 2) (h0 : 0 ≤ h) :
    0 ≤ normalizedBlockFactor k l h := by
  unfold normalizedBlockFactor
  exact div_nonneg (mul_nonneg (blockFactor_positive k l h hk h0).le (by positivity)) (by positivity)

theorem normalizedBlockFactor_small (h : ℝ) (h0 : 0 ≤ h) :
    normalizedBlockFactor 1 0 h = 1 ∧ normalizedBlockFactor 2 0 h = 3/2 ∧
    normalizedBlockFactor 1 1 h = 1+degreeTwoParameter h ∧
    normalizedBlockFactor 2 1 h = 3/2+6*degreeTwoParameter h ∧
    normalizedBlockFactor 1 2 h = 1+2*degreeTwoParameter h-8*degreeTwoParameter h^2 := by
  have ht : 1+h/3 ≠ 0 := by positivity
  have hd : 3+h ≠ 0 := by positivity
  norm_num [normalizedBlockFactor, blockFactor, Nat.descFactorial, degreeTwoParameter]
  field_simp
  constructor
  · ring
  constructor <;> ring

theorem normalizedBlockFactor_10_bound (l : ℕ) (h : ℝ) (hl : l ≤ 2)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) : normalizedBlockFactor 1 l h ≤ 9/8 := by
  have ht := normalizedBlockFactor_small h h0
  have hu := degreeTwoParameter_bounds h h0 h1
  have hl' : l=0 ∨ l=1 ∨ l=2 := by omega
  rcases hl' with rfl | rfl | rfl
  · rw [ht.1]; norm_num
  · rw [ht.2.2.1]; linarith
  · rw [ht.2.2.2.2]
    nlinarith [sq_nonneg (degreeTwoParameter h-1/8)]

theorem normalizedBlockFactor_20_bound (l : ℕ) (h : ℝ) (hl : l ≤ 1)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) : normalizedBlockFactor 2 l h ≤ 9/4 := by
  have ht := normalizedBlockFactor_small h h0
  have hu := degreeTwoParameter_bounds h h0 h1
  have hl' : l=0 ∨ l=1 := by omega
  rcases hl' with rfl | rfl
  · rw [ht.2.1]; norm_num
  · rw [ht.2.2.2.1]; linarith

end PoissonReserve.R019
