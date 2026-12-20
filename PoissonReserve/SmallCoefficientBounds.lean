module

public import PoissonReserve.SmallProfileAlgebra
public import PoissonReserve.CoefficientArrays


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem two_block_degree_three_homogeneous (a b e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hf : 0 ≤ f) :
    6 * ((81/32) * e * f * (a + b) + (27/16) * a * b * (e + f)) ≤
      (27/32) * (a+b+e+f)^3 := by
  let S := a+b+e+f
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  by_cases hz : S = 0
  · have ha0 : a=0 := by dsimp [S] at hz; linarith
    have hb0 : b=0 := by dsimp [S] at hz; linarith
    have he0 : e=0 := by dsimp [S] at hz; linarith
    have hf0 : f=0 := by dsimp [S] at hz; linarith
    simp [ha0,hb0,he0,hf0]
  · have hS : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hz)
    have hn : a/S+b/S+e/S+f/S=1 := by
      rw [← add_div, ← add_div, ← add_div]
      exact div_self hz
    have h := two_block_degree_three_activity_bound (a/S) (b/S) (e/S) (f/S)
      (div_nonneg ha hS0) (div_nonneg hb hS0) (div_nonneg he hS0) (div_nonneg hf hS0) hn
    have heq : 6 * ((81/32) * (e/S) * (f/S) * (a/S+b/S) +
        (27/16) * (a/S) * (b/S) * (e/S+f/S)) =
        (6 * ((81/32) * e * f * (a+b) + (27/16)*a*b*(e+f))) / S^3 := by
      field_simp
    rw [heq] at h
    exact (div_le_iff₀ (pow_pos hS 3)).mp h

theorem two_block_degree_four_homogeneous (a b e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hf : 0 ≤ f) :
    24 * (81/16) * a*b*e*f ≤ (243/512)*(a+b+e+f)^4 := by
  let S := a+b+e+f
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  by_cases hz : S = 0
  · have ha0 : a=0 := by dsimp [S] at hz; linarith
    have hb0 : b=0 := by dsimp [S] at hz; linarith
    have he0 : e=0 := by dsimp [S] at hz; linarith
    have hf0 : f=0 := by dsimp [S] at hz; linarith
    simp [ha0,hb0,he0,hf0]
  · have hS : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hz)
    have hn : a/S+b/S+e/S+f/S=1 := by
      rw [← add_div, ← add_div, ← add_div]
      exact div_self hz
    have h := two_block_degree_four_activity_bound (a/S) (b/S) (e/S) (f/S)
      (div_nonneg ha hS0) (div_nonneg hb hS0) (div_nonneg he hS0) (div_nonneg hf hS0) hn
    have heq : 24*(81/16)*(a/S)*(b/S)*(e/S)*(f/S) =
        (24*(81/16)*a*b*e*f)/S^4 := by field_simp
    rw [heq] at h
    exact (div_le_iff₀ (pow_pos hS 4)).mp h

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem arrayCoefficient_bound_by_elementary (q : Finset E → ℝ) (b : E → ℝ)
    (j : ℕ) (c : ℝ) (hb : ∀ e, 0 ≤ b e) (hq : ∀ A, A.card=j → q A ≤ c) :
    arrayCoefficient q b j ≤ c * elementaryCoefficient Finset.univ b j := by
  rw [arrayCoefficient_eq_powersetCard]
  unfold elementaryCoefficient monomial
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  exact mul_le_mul_of_nonneg_right (hq A (Finset.mem_powersetCard.mp hA).2)
    (Finset.prod_nonneg (fun e _ => hb e))

theorem array_degree_three_card_le_three (q : Finset E → ℝ) (b : E → ℝ)
    (p : ℝ) (hp : 0 ≤ p) (hb : ∀ e, 0 ≤ b e) (hcard : Fintype.card E ≤ 3)
    (hq : ∀ A, A.card=3 → q A ≤ (81/32)*p^3) :
    6 * arrayCoefficient q b 3 ≤ (9/16)*(p * ∑ e, b e)^3 := by
  have hqbound := arrayCoefficient_bound_by_elementary q b 3 ((81/32)*p^3) hb hq
  have hm := maclaurin_finset (Finset.univ : Finset E) b 3 (fun e _ => hb e)
  have hsum : 0 ≤ ∑ e, b e := Finset.sum_nonneg (fun e _ => hb e)
  have hc : 0 ≤ (81/32)*p^3 := by positivity
  have hmac := mul_le_mul_of_nonneg_left hm hc
  have hf : 6 * arrayCoefficient q b 3 ≤
      6 * ((81/32)*p^3 * ((Fintype.card E).choose 3 : ℝ) *
        ((∑ e, b e)/(Fintype.card E : ℝ))^3) := by
    simpa only [Finset.card_univ, mul_assoc] using
      mul_le_mul_of_nonneg_left (hqbound.trans hmac) (by norm_num : (0 : ℝ) ≤ 6)
  have hn : Fintype.card E=0 ∨ Fintype.card E=1 ∨ Fintype.card E=2 ∨ Fintype.card E=3 := by omega
  rcases hn with hn | hn | hn | hn
  all_goals
    norm_num [hn, Nat.choose] at hf
    nlinarith [pow_nonneg (mul_nonneg hp hsum) 3]

theorem arrayCoefficient_three_four_expansion (q : Finset E → ℝ) (b : E → ℝ)
    (a c e f : E) (hac : a ≠ c) (hae : a ≠ e) (haf : a ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hef : e ≠ f)
    (hU : (Finset.univ : Finset E) = {a,c,e,f}) :
    arrayCoefficient q b 3 = q {a,c,e}*b a*b c*b e + q {a,c,f}*b a*b c*b f +
      q {a,e,f}*b a*b e*b f + q {c,e,f}*b c*b e*b f := by
  rw [arrayCoefficient_eq_powersetCard, hU]
  have h1 : ({f} : Finset E).powersetCard 1 = {{f}} := by
    simpa using Finset.powersetCard_self ({f} : Finset E)
  have h2 : ({f} : Finset E).powersetCard 2 = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  have h3 : ({f} : Finset E).powersetCard 3 = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  have h12 : ({a,c,f} : Finset E) ≠ {a,e,f} := by
    intro h
    have hh := Finset.ext_iff.mp h c
    simp [Ne.symm hac, hce, hcf] at hh
  have h13 : ({a,c,f} : Finset E) ≠ {c,e,f} := by
    intro h
    have hh := Finset.ext_iff.mp h a
    simp [hac, hae, haf] at hh
  have h10 : ({a,c,f} : Finset E) ≠ {a,c,e} := by
    intro h
    have hh := Finset.ext_iff.mp h f
    simp [Ne.symm haf, Ne.symm hcf, Ne.symm hef] at hh
  have h23 : ({a,e,f} : Finset E) ≠ {c,e,f} := by
    intro h
    have hh := Finset.ext_iff.mp h a
    simp [hac, hae, haf] at hh
  have h20 : ({a,e,f} : Finset E) ≠ {a,c,e} := by
    intro h
    have hh := Finset.ext_iff.mp h f
    simp [Ne.symm haf, Ne.symm hcf, Ne.symm hef] at hh
  have h30 : ({c,e,f} : Finset E) ≠ {a,c,e} := by
    intro h
    have hh := Finset.ext_iff.mp h f
    simp [Ne.symm haf, Ne.symm hcf, Ne.symm hef] at hh
  simp [Finset.powersetCard_succ_insert, h1,h2,h3,hac,hae,haf,hce,hcf,hef,
    h12,h13,h10,h23,h20,h30, mul_assoc]
  ring

theorem arrayCoefficient_four_four_expansion (q : Finset E → ℝ) (b : E → ℝ)
    (a c e f : E) (hac : a ≠ c) (hae : a ≠ e) (haf : a ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hef : e ≠ f)
    (hU : (Finset.univ : Finset E) = {a,c,e,f}) :
    arrayCoefficient q b 4 = q {a,c,e,f}*b a*b c*b e*b f := by
  rw [arrayCoefficient_eq_powersetCard, hU]
  have hc : ({a,c,e,f} : Finset E).card=4 := by simp [hac,hae,haf,hce,hcf,hef]
  rw [← hc, Finset.powersetCard_self]
  simp [hac,hae,haf,hce,hcf,hef, mul_assoc]

end PoissonReserve.R019
