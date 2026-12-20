module

public import PoissonReserve.Paper1.TwoSevenEnum
public import PoissonReserve.TwoBlockGeometry

/-!
# Layouts of compatible supports with two blocks, and the scalar inequalities

A compatible support has at most four edges; with three edges two of them share a source, with
four edges each block carries one private edge and one more edge (`two_block_four_layout`).
The quadratic, cubic and quartic inequalities that close the degree-two, three and four bounds.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R] in
theorem two_block_other (hB : Fintype.card B = 2) (b₀ : B) :
    ∃ b₁, b₀ ≠ b₁ ∧ (Finset.univ : Finset B) = {b₀, b₁} := by
  obtain ⟨x, y, hxy, hU⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset B).card = 2 by simpa using hB)
  have hb : b₀ = x ∨ b₀ = y := by simpa [hU] using Finset.mem_univ b₀
  rcases hb with rfl | rfl
  · exact ⟨y, hxy, hU⟩
  · exact ⟨x, Ne.symm hxy, by rw [hU, Finset.pair_comm]⟩

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R] in
theorem two_block_third (hB : Fintype.card B = 2) (b₀ b₁ b₂ : B) (h01 : b₀ ≠ b₁) (h02 : b₀ ≠ b₂) :
    b₁ = b₂ := by
  obtain ⟨c, hc, hU⟩ := two_block_other hB b₀
  have h1 : b₁ = b₀ ∨ b₁ = c := by simpa [hU] using Finset.mem_univ b₁
  have h2 : b₂ = b₀ ∨ b₂ = c := by simpa [hU] using Finset.mem_univ b₂
  rcases h1 with h1 | h1
  · exact (h01 h1.symm).elim
  rcases h2 with h2 | h2
  · exact (h02 h2.symm).elim
  rw [h1, h2]

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem compatible_card_le (net : PhysicalIncidence E B R) [Fintype B]
    (T : Finset E) (hT : compatibleSet (physicalCompatible net) T) :
    T.card ≤ 2 * Fintype.card B := by
  have hr := R018.compatible_support_rank
    (restrictIncidence net _ hT).source (restrictIncidence net _ hT).column
    (restrictIncidence net _ hT).columnInjective
  simpa using hr

omit [Fintype E] [Fintype R] [DecidableEq R] in
theorem three_layout (net : PhysicalIncidence E B R) (hB : Fintype.card B = 2)
    (T : Finset E) (hT : compatibleSet (physicalCompatible net) T) (h3 : T.card = 3) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ T = {x, y, z} ∧ net.source x = net.source y ∧
      net.source z ≠ net.source x := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  have hnot : ¬ (net.source a = net.source b ∧ net.source a = net.source c) := by
    rintro ⟨h1, h2⟩
    have c1 := compat_col_ne net _ hT a b (by simp) (by simp) hab h1
    have c2 := compat_col_ne net _ hT a c (by simp) (by simp) hac h2
    have c3 := compat_col_ne net _ hT b c (by simp) (by simp) hbc (h1.symm.trans h2)
    revert c1 c2 c3
    generalize net.column a = ca
    generalize net.column b = cb
    generalize net.column c = cc
    intro c1 c2 c3
    fin_cases ca <;> fin_cases cb <;> fin_cases cc <;> simp_all
  by_cases hsab : net.source a = net.source b
  · refine ⟨a, b, c, hab, hac, hbc, rfl, hsab, ?_⟩
    intro h; exact hnot ⟨hsab, h.symm⟩
  by_cases hsac : net.source a = net.source c
  · refine ⟨a, c, b, hac, hab, Ne.symm hbc, by rw [Finset.pair_comm], hsac, ?_⟩
    intro h; exact hsab h.symm
  · have hbc' := two_block_third hB _ _ _ hsab hsac
    refine ⟨b, c, a, hbc, Ne.symm hab, Ne.symm hac, ?_, hbc', fun h => hsab h⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype E] [Fintype R] [DecidableEq R] in
theorem four_layout (net : PhysicalIncidence E B R) (hB : Fintype.card B = 2)
    (T : Finset E) (hT : compatibleSet (physicalCompatible net) T) (h4 : T.card = 4) :
    ∃ u e v f, u ≠ e ∧ u ≠ v ∧ u ≠ f ∧ e ≠ v ∧ e ≠ f ∧ v ≠ f ∧ T = {u, e, v, f} ∧
      net.source e = net.source u ∧ net.source f = net.source v ∧
      net.source u ≠ net.source v ∧ net.requester u = none ∧ net.requester v = none := by
  obtain ⟨a, b, e, f, hae, hbf, hab, hea, hfb, hra, hrb, hU⟩ :=
    two_block_four_layout (restrictIncidence net T hT) hB (by simpa using h4)
  simp only [restrict_source, restrict_requester] at hab hea hfb hra hrb
  have v1 : a.val ≠ e.val := fun h => hae (Subtype.ext h)
  have v2 : a.val ≠ b.val := fun h => hab (by rw [h])
  have v3 : a.val ≠ f.val := fun h => hab (by rw [h, hfb])
  have v4 : e.val ≠ b.val := fun h => hab (by rw [← hea, h])
  have v5 : e.val ≠ f.val := fun h => hab (by rw [← hea, h, hfb])
  have v6 : b.val ≠ f.val := fun h => hbf (Subtype.ext h)
  refine ⟨a.val, e.val, b.val, f.val, v1, v2, v3, v4, v5, v6, ?_, hea, hfb, hab, hra, hrb⟩
  ext x
  constructor
  · intro hx
    have hm : (⟨x, hx⟩ : T) ∈ (Finset.univ : Finset T) := Finset.mem_univ _
    rw [hU] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h | h <;> rw [← h] <;> simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp

omit [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem moment_support (incl : Finset E → ℝ) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) (j : ℕ) :
    (∑ S ∈ (Finset.univ : Finset E).powersetCard j, incl S * monomial S y) =
      ∑ S ∈ (support y).powersetCard j, incl S * monomial S y := by
  symm
  apply Finset.sum_subset
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, hS.2⟩
  · intro S hS hS'
    have hn : ¬ S ⊆ support y := fun h =>
      hS' (Finset.mem_powersetCard.2 ⟨h, (Finset.mem_powersetCard.1 hS).2⟩)
    obtain ⟨x, hxS, hx⟩ := Finset.not_subset.1 hn
    have h0 : y x = 0 := activity_zero_off_support y hy x hx
    simp [monomial, Finset.prod_eq_zero hxS h0]

/-! ## Scalar inequalities -/

theorem quad_nonneg (A B C x y : ℝ) (hA : 0 < A) (hAC : B ^ 2 ≤ A * C) :
    0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
  have h : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) =
      (A * x + B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by ring
  have h2 : 0 ≤ A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) := by
    rw [h]; nlinarith [sq_nonneg (A * x + B * y), sq_nonneg y]
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg hA hneg
  linarith

theorem quad_nonneg' (A B C x y : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hAC : B ^ 2 ≤ A * C) :
    0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
  rcases hA.lt_or_eq with hA | hA
  · exact quad_nonneg A B C x y hA hAC
  · subst hA
    have hB : B = 0 := by nlinarith [sq_nonneg B]
    subst hB
    nlinarith [sq_nonneg y]

theorem deg2_four_ineq (s dpp dps dss K U E V F : ℝ) (hU : 0 ≤ U) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hF : 0 ≤ F) (hdpp : 0 ≤ dpp) (hdss : 0 ≤ dss) (hY : (s - dps) ^ 2 ≤ dpp * dss)
    (hA : 0 < 4 * K - 2 * dpp)
    (hAC : (4 * K - 2 * (s + dps)) ^ 2 ≤ (4 * K - 2 * dpp) * (4 * K - 2 * dss)) :
    2 * (s * (U * E + V * F) + dpp * (U * V) + dps * (U * F + E * V) + dss * (E * F)) ≤
      K * (U + E + V + F) ^ 2 := by
  have X := quad_nonneg (4 * K - 2 * dpp) (4 * K - 2 * (s + dps)) (4 * K - 2 * dss)
    ((U + V) / 2) ((E + F) / 2) hA hAC
  have Y := quad_nonneg' (2 * dpp) (-(2 * (s - dps))) (2 * dss) ((U - V) / 2) ((E - F) / 2)
    (by linarith) (by linarith) (by nlinarith)
  have key : K * (U + E + V + F) ^ 2 -
      2 * (s * (U * E + V * F) + dpp * (U * V) + dps * (U * F + E * V) + dss * (E * F)) =
      ((4 * K - 2 * dpp) * ((U + V) / 2) ^ 2 + 2 * (4 * K - 2 * (s + dps)) * ((U + V) / 2) *
        ((E + F) / 2) + (4 * K - 2 * dss) * ((E + F) / 2) ^ 2) +
      (2 * dpp * ((U - V) / 2) ^ 2 + 2 * (-(2 * (s - dps))) * ((U - V) / 2) * ((E - F) / 2) +
        2 * dss * ((E - F) / 2) ^ 2) := by ring
  linarith

theorem deg2_three_ineq (S D K x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hS : 0 ≤ S)
    (hA : 0 ≤ 2 * K - S) (hK : 0 ≤ K) (hAC : (K - D) ^ 2 ≤ (K - S / 2) * K) :
    2 * (S * (x * y) + D * (x * z + y * z)) ≤ K * (x + y + z) ^ 2 := by
  have Q := quad_nonneg' (K - S / 2) (K - D) K (x + y) z (by linarith) hK hAC
  have h1 : 0 ≤ S * (x - y) ^ 2 := mul_nonneg hS (sq_nonneg _)
  nlinarith

theorem deg2_two_ineq (S K x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 0 ≤ K) (hS : S ≤ 2 * K) :
    2 * (S * (x * y)) ≤ K * (x + y) ^ 2 := by
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  nlinarith [mul_nonneg (sub_nonneg.2 hS) hxy, mul_nonneg hK (sq_nonneg (x - y))]

theorem amgm3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
      (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x))),
    mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (z - x)),
    mul_nonneg hz (sq_nonneg (x - y))]

theorem deg3_three_ineq (k K x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (hkK : 2 * k ≤ 9 * K) : 6 * (k * (x * y * z)) ≤ K * (x + y + z) ^ 3 := by
  have h := amgm3 x y z hx hy hz
  have hxyz : 0 ≤ x * y * z := by positivity
  nlinarith [mul_nonneg hk hxyz]

theorem deg3_four_ineq (P D3 U E V F : ℝ) (hP : 0 ≤ P) (hU : 0 ≤ U) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hF : 0 ≤ F) (hD : 433 / 500 ≤ D3) :
    6 * (44 / 25 * P * (U * V * (E + F)) + 127 / 50 * P * (E * F * (U + V))) ≤
      D3 * P * (U + E + V + F) ^ 3 := by
  have hUV : U * V ≤ (U + V) ^ 2 / 4 := by nlinarith [sq_nonneg (U - V)]
  have hEF : E * F ≤ (E + F) ^ 2 / 4 := by nlinarith [sq_nonneg (E - F)]
  set a := U + V with ha
  set b := E + F with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have h1 : U * V * b ≤ a ^ 2 / 4 * b := mul_le_mul_of_nonneg_right hUV hb0
  have h2 : E * F * a ≤ b ^ 2 / 4 * a := mul_le_mul_of_nonneg_right hEF ha0
  have hsum : U + E + V + F = a + b := by rw [ha, hb]; ring
  rw [hsum]
  have cubic : 6 * (44 / 25 * (a ^ 2 / 4 * b) + 127 / 50 * (b ^ 2 / 4 * a)) ≤
      433 / 500 * (a + b) ^ 3 := by
    nlinarith [mul_nonneg ha0 (sq_nonneg (a - b)), mul_nonneg hb0 (sq_nonneg (a - b)),
      mul_nonneg ha0 (sq_nonneg (a - 2 * b / 3)), mul_nonneg hb0 (sq_nonneg (a - 2 * b / 3)),
      mul_nonneg (mul_nonneg ha0 hb0) ha0, mul_nonneg (mul_nonneg ha0 hb0) hb0,
      pow_nonneg ha0 3, pow_nonneg hb0 3]
  have hab3 : 0 ≤ (a + b) ^ 3 := by positivity
  have e1 : 0 ≤ 44 / 25 * P * (a ^ 2 / 4 * b - U * V * b) := by
    apply mul_nonneg (by positivity); linarith
  have e2 : 0 ≤ 127 / 50 * P * (b ^ 2 / 4 * a - E * F * a) := by
    apply mul_nonneg (by positivity); linarith
  have e3 : 0 ≤ P * (433 / 500 * (a + b) ^ 3 -
      6 * (44 / 25 * (a ^ 2 / 4 * b) + 127 / 50 * (b ^ 2 / 4 * a))) :=
    mul_nonneg hP (by linarith)
  have e4 : 0 ≤ (D3 - 433 / 500) * P * (a + b) ^ 3 :=
    mul_nonneg (mul_nonneg (by linarith) hP) hab3
  nlinarith

theorem deg4_four_ineq (k K U E V F : ℝ) (hU : 0 ≤ U) (hE : 0 ≤ E) (hV : 0 ≤ V) (hF : 0 ≤ F)
    (hk : 0 ≤ k) (hkK : 3 * k ≤ 32 * K) :
    24 * (k * (U * E * V * F)) ≤ K * (U + E + V + F) ^ 4 := by
  have hUV : U * V ≤ (U + V) ^ 2 / 4 := by nlinarith [sq_nonneg (U - V)]
  have hEF : E * F ≤ (E + F) ^ 2 / 4 := by nlinarith [sq_nonneg (E - F)]
  have hab : (U + V) * (E + F) ≤ (U + E + V + F) ^ 2 / 4 := by
    nlinarith [sq_nonneg (U + V - E - F)]
  have hp : U * E * V * F ≤ (U + E + V + F) ^ 4 / 256 := by
    have h1 : U * E * V * F = (U * V) * (E * F) := by ring
    have h2 : (U * V) * (E * F) ≤ ((U + V) ^ 2 / 4) * ((E + F) ^ 2 / 4) :=
      mul_le_mul hUV hEF (by positivity) (by positivity)
    have h3 : ((U + V) ^ 2 / 4) * ((E + F) ^ 2 / 4) = ((U + V) * (E + F)) ^ 2 / 16 := by ring
    have h4 : ((U + V) * (E + F)) ^ 2 ≤ ((U + E + V + F) ^ 2 / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hab 2
    rw [h1]; nlinarith
  have hp0 : 0 ≤ U * E * V * F := by positivity
  have hK : 0 ≤ K := by linarith
  have hs4 : 0 ≤ (U + E + V + F) ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hp hk, mul_nonneg hK hs4]

end PoissonReserve.Paper1
