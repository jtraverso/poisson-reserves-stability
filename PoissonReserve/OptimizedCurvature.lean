module

public import PoissonReserve.ConditionalRatios

/-! The optimized budget enters the existing curvature/Schur bridge at N=46s. -/

@[expose] public section


noncomputable section

open scoped BigOperators

namespace PoissonReserve.R018

open PoissonReserve.R017

theorem optimized_remaining_rank_bound (s r a : ℕ) (hr : r ≤ 2*s) (ha : a ≤ r) :
    ((r-a : ℕ) : ℝ) ≤ ((46*s-a : ℕ) : ℝ)*(1-(241/252 : ℝ)) := by
  have hra : a ≤ 46*s := by omega
  rw [Nat.cast_sub ha, Nat.cast_sub hra]
  have hr' : (r : ℝ) ≤ 2*(s : ℝ) := by exact_mod_cast hr
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hs' : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  push_cast
  nlinarith

theorem optimized_remaining_degree_gt_one (s r a : ℕ)
    (hs : 1 ≤ s) (hr : r ≤ 2*s) (ha : a ≤ r) :
    1 < ((46*s-a : ℕ) : ℝ) := by
  have hnat : 1 < 46*s-a := by omega
  exact_mod_cast hnat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem optimized_conditional_curvature (w : ι → ℝ) (R : ι → ι → ℝ)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ 241/252)
    (x : ι → ℝ) :
    (11/252)*squareEnergy x ≤ interactionForm (conditionalMatrix R) x := by
  have hc := conditional_curvature w R (241/252) hw hR hrow x
  norm_num at hc
  exact hc

theorem optimized_conditional_schur (w : ι → ℝ) (R : ι → ι → ℝ)
    (s r a : ℕ) (hs : 1 ≤ s) (hr : r ≤ 2*s) (ha : a ≤ r)
    (hcard : Fintype.card ι ≤ r-a)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ 241/252)
    (x : ι → ℝ) :
    -interactionForm (conditionalMatrix R) x+
      (∑ e, x e)^2/((46*s-a : ℕ) : ℝ) ≤ 0 := by
  have hm := optimized_remaining_degree_gt_one s r a hs hr ha
  have hc : (Fintype.card ι : ℝ) ≤ ((46*s-a : ℕ) : ℝ)*(1-(241/252 : ℝ)) := by
    have hcard' : (Fintype.card ι : ℝ) ≤ ((r-a : ℕ) : ℝ) := by exact_mod_cast hcard
    exact hcard'.trans (optimized_remaining_rank_bound s r a hr ha)
  exact conditional_schur w R (241/252) ((46*s-a : ℕ) : ℝ) hw hR hrow (by linarith) hc x

theorem optimized_conditionalHessian_bound (w : ι → ℝ) (R : ι → ι → ℝ)
    (s r a : ℕ) (hs : 1 ≤ s) (hr : r ≤ 2*s) (ha : a ≤ r)
    (hcard : Fintype.card ι ≤ r-a)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ 241/252)
    (p : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    conditionalHessianQuadratic ((46*s-a : ℕ) : ℝ) R p t x ≤
      ((46*s-a : ℕ) : ℝ)*(((46*s-a : ℕ) : ℝ)-1)*
        (t+(∑ e, p e*x e)/((46*s-a : ℕ) : ℝ))^2 := by
  have hm := optimized_remaining_degree_gt_one s r a hs hr ha
  rw [conditionalHessian_completed_square _ R p t x (by linarith)]
  have hschur := optimized_conditional_schur w R s r a hs hr ha hcard hw hR hrow
    (fun e => p e*x e)
  linarith

theorem optimized_conditionalHessian_no_positive_plane
    (w : ι → ℝ) (R : ι → ι → ℝ)
    (s r a : ℕ) (hs : 1 ≤ s) (hr : r ≤ 2*s) (ha : a ≤ r)
    (hcard : Fintype.card ι ≤ r-a)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ 241/252)
    (p : ι → ℝ) (t₁ t₂ : ℝ) (x₁ x₂ : ι → ℝ) :
    ¬ (∀ u v : ℝ, u ≠ 0 ∨ v ≠ 0 →
      0 < conditionalHessianQuadratic ((46*s-a : ℕ) : ℝ) R p (u*t₁+v*t₂)
        (fun e => u*x₁ e+v*x₂ e)) := by
  have hm := optimized_remaining_degree_gt_one s r a hs hr ha
  have hc : (Fintype.card ι : ℝ) ≤ ((46*s-a : ℕ) : ℝ)*(1-(241/252 : ℝ)) := by
    have hcard' : (Fintype.card ι : ℝ) ≤ ((r-a : ℕ) : ℝ) := by exact_mod_cast hcard
    exact hcard'.trans (optimized_remaining_rank_bound s r a hr ha)
  exact conditionalHessian_no_positive_plane w R (241/252) ((46*s-a : ℕ) : ℝ)
    hw hR hrow (by linarith) hc p t₁ t₂ x₁ x₂

end PoissonReserve.R018
