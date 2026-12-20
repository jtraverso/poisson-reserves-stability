module

public import PoissonReserve.RescueBankInflation
public import PoissonReserve.BankMixedMoments


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
variable {E : Type*} [DecidableEq E]

def subsetTransform (c : ℕ → ℝ) (x y : E → ℝ) (S : Finset E) (r : ℕ) : ℝ :=
  ∑ T ∈ S.powerset, c (r + T.card) * (∏ e ∈ T, y e) * ∏ e ∈ S \ T, x e

theorem subsetTransform_empty (c : ℕ → ℝ) (x y : E → ℝ) (r : ℕ) :
    subsetTransform c x y ∅ r = c r := by simp [subsetTransform]

theorem subsetTransform_insert (c : ℕ → ℝ) (x y : E → ℝ)
    (S : Finset E) (i : E) (hi : i ∉ S) (r : ℕ) :
    subsetTransform c x y (insert i S) r =
      x i * subsetTransform c x y S r + y i * subsetTransform c x y S (r+1) := by
  unfold subsetTransform
  rw [Finset.sum_powerset_insert hi, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro T hT
    have hTi : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
    have hs : insert i S \ T = insert i (S \ T) := by
      ext e
      by_cases he : e = i <;> simp [he, hTi]
    rw [hs, Finset.prod_insert (by simp [hi])]
    ring
  · apply Finset.sum_congr rfl
    intro T hT
    have hTi : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
    have hs : insert i S \ insert i T = S \ T := by
      ext e
      by_cases he : e = i <;> simp [he, hi]
    rw [hs, Finset.card_insert_of_notMem hTi, Finset.prod_insert hTi]
    rw [show r+(T.card+1)=r+1+T.card by omega]
    ring

theorem subsetTransform_binomial_bound (c : ℕ → ℝ) (x y : E → ℝ)
    (S : Finset E) (p : ℝ) (J r : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : ∀ k < J, c k ≤ c (k+1))
    (hx : ∀ e ∈ S, 0 ≤ x e) (hy : ∀ e ∈ S, 0 ≤ y e)
    (hprob : ∀ e ∈ S, y e ≤ p*(x e+y e)) (hcap : r+S.card ≤ J) :
    subsetTransform c x y S r ≤
      binomialTransform c p S.card r * ∏ e ∈ S, (x e+y e) := by
  induction S using Finset.induction_on generalizing r with
  | empty => simp [subsetTransform, binomialTransform]
  | @insert i S hi ih =>
      have hcard : (insert i S).card = S.card+1 := Finset.card_insert_of_notMem hi
      have hxs := fun e he => hx e (Finset.mem_insert_of_mem he)
      have hys := fun e he => hy e (Finset.mem_insert_of_mem he)
      have hps := fun e he => hprob e (Finset.mem_insert_of_mem he)
      have h0 := ih r hxs hys hps (by omega)
      have h1 := ih (r+1) hxs hys hps (by omega)
      have hs := binomialTransform_mono_start_bounded c p J S.card r hp hp1 hc (by omega)
      have hprod : 0 ≤ ∏ e ∈ S, (x e+y e) :=
        Finset.prod_nonneg (fun e he => add_nonneg (hxs e he) (hys e he))
      have hxi := hx i (Finset.mem_insert_self _ _)
      have hyi := hy i (Finset.mem_insert_self _ _)
      have hpi := hprob i (Finset.mem_insert_self _ _)
      rw [subsetTransform_insert c x y S i hi, hcard, Finset.prod_insert hi]
      change _ ≤ ((1-p)*binomialTransform c p S.card r +
        p*binomialTransform c p S.card (r+1)) * ((x i+y i)*_)
      calc
        _ ≤ x i*(binomialTransform c p S.card r * ∏ e ∈ S, (x e+y e)) +
            y i*(binomialTransform c p S.card (r+1) * ∏ e ∈ S, (x e+y e)) :=
          add_le_add (mul_le_mul_of_nonneg_left h0 hxi) (mul_le_mul_of_nonneg_left h1 hyi)
        _ ≤ _ := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (mul_nonneg (sub_nonneg.mpr hs) hprod)]

theorem subsetTransform_bank_scale (d : ℝ) (hd : d ≠ 0)
    (x y : E → ℝ) (S : Finset E) :
    subsetTransform (fun k => 1/bankDenominator d k) x y S 0 =
      subsetTransform (rescueBankRho d) x (fun e => y e/d) S 0 := by
  unfold subsetTransform
  apply Finset.sum_congr rfl
  intro T _
  simp only [Nat.zero_add, rescueBankRho, Finset.prod_div_distrib, Finset.prod_const]
  field_simp

theorem rescue_fraction_bound (d q t x y : ℝ) (hd : 0 < d) (hq : 0 < q)
    (ht : 0 ≤ t) (hx : q ≤ x) (hy : y ≤ t) :
    y/d ≤ (t/(d*q+t))*(x+y/d) := by
  have hden : 0 < d*q+t := by positivity
  have hnum : y*q ≤ t*x :=
    (mul_le_mul_of_nonneg_right hy hq.le).trans (mul_le_mul_of_nonneg_left hx ht)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).2
  have hcancel : y/d*d = y := div_mul_cancel₀ y (ne_of_gt hd)
  have hscaled : (y/d)*d*q = y*q := congrArg (fun z => z*q) hcancel
  nlinarith

theorem rescue_bank_polynomial_bound (d q t : ℝ) (x y : E → ℝ) (S : Finset E)
    (hd : 0 < d) (hq : 0 < q) (ht : 0 ≤ t)
    (hx : ∀ e ∈ S, q ≤ x e) (hy : ∀ e ∈ S, 0 ≤ y e ∧ y e ≤ t)
    (hphys : 2*(S.card : ℝ) ≤ d+1) :
    subsetTransform (fun k => 1/bankDenominator d k) x y S 0 ≤
      rescueBankInflation d q t S.card * ∏ e ∈ S, (x e+y e/d) := by
  rw [subsetTransform_bank_scale d (ne_of_gt hd),
    rescueBankInflation_binomial d q t S.card hd hq ht]
  apply subsetTransform_binomial_bound _ _ _ _ _ S.card 0
  · positivity
  · exact (div_le_one (by positivity : 0 < d*q+t)).2 (by nlinarith [mul_pos hd hq])
  · intro k hk
    exact rescueBankRho_mono d S.card k hd hphys hk
  · intro e he
    exact hq.le.trans (hx e he)
  · intro e he
    exact div_nonneg (hy e he).1 hd.le
  · intro e he
    exact rescue_fraction_bound d q t (x e) (y e) hd hq ht (hx e he) (hy e he).2
  · omega

end PoissonReserve.R019
