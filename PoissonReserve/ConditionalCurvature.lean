module

public import PoissonReserve.RedirectionOptimization
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite conditional curvature and its Schur consequence

This module proves the finite weighted-row-budget implication used between
(A.8) and (A.9), then proves the rank-one Schur-complement inequality and
its completed-square consequence for the displayed conditional Hessian.
The index type is arbitrary and finite. No network-size cutoff is present.
Instantiation of the local incidence table and the external Lorentzian
characterization are separate obligations, not additional assumptions hidden
inside any closure principle here.
-/

@[expose] public section


noncomputable section

open scoped BigOperators

namespace PoissonReserve.R017

variable {ι : Type*} [Fintype ι]

def squareEnergy (x : ι → ℝ) : ℝ := ∑ e, x e ^ 2

def interactionForm (C : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ e, ∑ f, C e f * x e * x f

def weightedRowBudget (w : ι → ℝ) (C : ι → ι → ℝ) (e : ι) : ℝ :=
  ∑ f, |C e f| * (w f / w e)

theorem squareEnergy_nonneg (x : ι → ℝ) : 0 ≤ squareEnergy x := by
  exact Finset.sum_nonneg (fun e _ => sq_nonneg (x e))

theorem weighted_young (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ (b/a)*x^2 + (a/b)*y^2 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hid : a*b*((b/a)*x^2 + (a/b)*y^2 - 2*x*y) = (b*x-a*y)^2 := by
    field_simp
    ring
  have hab : 0 < a*b := mul_pos ha hb
  have hp : 0 ≤ a*b*((b/a)*x^2 + (a/b)*y^2 - 2*x*y) := by
    rw [hid]
    exact sq_nonneg _
  have hd := nonneg_of_mul_nonneg_right hp hab
  linarith

theorem weighted_young_signed (a b c x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*c*x*y ≤ |c| *((b/a)*x^2 + (a/b)*y^2) := by
  have habs : c*x*y ≤ |c| *|x| *|y| := by
    calc
      c*x*y ≤ |c*x*y| := le_abs_self _
      _ = |c| *|x| *|y| := by rw [abs_mul, abs_mul]
  have hy := mul_le_mul_of_nonneg_left (weighted_young a b |x| |y| ha hb)
    (abs_nonneg c)
  simp only [sq_abs] at hy
  nlinarith

theorem weighted_row_sum_identity (w : ι → ℝ) (C : ι → ι → ℝ)
    (hC : ∀ e f, C e f = C f e) (x : ι → ℝ) :
    (∑ e, ∑ f, |C e f| *((w f/w e)*x e^2 + (w e/w f)*x f^2)) =
      2*∑ e, weightedRowBudget w C e*x e^2 := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hfirst : (∑ e, ∑ f, |C e f| *((w f/w e)*x e^2)) =
      ∑ e, weightedRowBudget w C e*x e^2 := by
    unfold weightedRowBudget
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    ring
  have hsecond : (∑ e, ∑ f, |C e f| *((w e/w f)*x f^2)) =
      ∑ e, weightedRowBudget w C e*x e^2 := by
    rw [Finset.sum_comm]
    convert hfirst using 1
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    rw [hC f e]
  rw [hfirst, hsecond]
  ring

theorem interaction_le_weighted_budget (w : ι → ℝ) (C : ι → ι → ℝ)
    (hw : ∀ e, 0 < w e) (hC : ∀ e f, C e f = C f e) (x : ι → ℝ) :
    interactionForm C x ≤ ∑ e, weightedRowBudget w C e*x e^2 := by
  have hsum : (∑ e, ∑ f, 2*C e f*x e*x f) ≤
      ∑ e, ∑ f, |C e f| *((w f/w e)*x e^2 + (w e/w f)*x f^2) := by
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro f _
    exact weighted_young_signed (w e) (w f) (C e f) (x e) (x f) (hw e) (hw f)
  have hleft : (∑ e, ∑ f, 2*C e f*x e*x f) = 2*interactionForm C x := by
    unfold interactionForm
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    ring
  rw [hleft, weighted_row_sum_identity w C hC x] at hsum
  linarith

theorem weighted_budget_coercivity (w : ι → ℝ) (C : ι → ι → ℝ) (θ : ℝ)
    (hw : ∀ e, 0 < w e) (hC : ∀ e f, C e f = C f e)
    (hrow : ∀ e, weightedRowBudget w C e ≤ θ) (x : ι → ℝ) :
    (1-θ)*squareEnergy x ≤ squareEnergy x-interactionForm C x := by
  have hbound : (∑ e, weightedRowBudget w C e*x e^2) ≤ θ*squareEnergy x := by
    unfold squareEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hrow e) (sq_nonneg _))
  have h := interaction_le_weighted_budget w C hw hC x
  nlinarith

theorem sum_square_le_card_energy (x : ι → ℝ) :
    (∑ e, x e)^2 ≤ (Fintype.card ι : ℝ)*squareEnergy x := by
  simpa [squareEnergy] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) x)

theorem rank_one_le_energy (κ m : ℝ) (hm : 0 < m)
    (hcard : (Fintype.card ι : ℝ) ≤ m*κ) (x : ι → ℝ) :
    (∑ e, x e)^2/m ≤ κ*squareEnergy x := by
  apply (div_le_iff₀ hm).2
  have hcs := sum_square_le_card_energy x
  have hbound := mul_le_mul_of_nonneg_right hcard (squareEnergy_nonneg x)
  nlinarith

theorem weighted_budget_schur (w : ι → ℝ) (C : ι → ι → ℝ) (θ m : ℝ)
    (hw : ∀ e, 0 < w e) (hC : ∀ e f, C e f = C f e)
    (hrow : ∀ e, weightedRowBudget w C e ≤ θ)
    (hm : 0 < m) (hcard : (Fintype.card ι : ℝ) ≤ m*(1-θ)) (x : ι → ℝ) :
    -squareEnergy x+interactionForm C x+(∑ e, x e)^2/m ≤ 0 := by
  have hc := weighted_budget_coercivity w C θ hw hC hrow x
  have hr := rank_one_le_energy (1-θ) m hm hcard x
  linarith

variable [DecidableEq ι]

def conditionalExcess (R : ι → ι → ℝ) (e f : ι) : ℝ :=
  if e = f then 0 else R e f-1

def conditionalMatrix (R : ι → ι → ℝ) (e f : ι) : ℝ :=
  if e = f then 1 else 1-R e f

omit [Fintype ι] in
theorem conditionalExcess_symmetric (R : ι → ι → ℝ)
    (hR : ∀ e f, R e f = R f e) :
    ∀ e f, conditionalExcess R e f = conditionalExcess R f e := by
  intro e f
  by_cases h : e = f
  · subst f
    rfl
  · simp [conditionalExcess, h, Ne.symm h, hR e f]

theorem conditional_row_budget_erase (w : ι → ℝ) (R : ι → ι → ℝ) (e : ι) :
    weightedRowBudget w (conditionalExcess R) e =
      ∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e) := by
  unfold weightedRowBudget
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
  have hdiag : conditionalExcess R e e = 0 := by simp [conditionalExcess]
  rw [hdiag]
  simp only [abs_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro f hf
  have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
  simp [conditionalExcess, Ne.symm hfe]

theorem conditionalMatrix_form (R : ι → ι → ℝ) (x : ι → ℝ) :
    interactionForm (conditionalMatrix R) x =
      squareEnergy x-interactionForm (conditionalExcess R) x := by
  have hpoint : ∀ e f, conditionalMatrix R e f*x e*x f =
      (if f = e then x e^2 else 0)-conditionalExcess R e f*x e*x f := by
    intro e f
    by_cases h : e = f
    · subst f
      simp [conditionalMatrix, conditionalExcess, pow_two]
    · simp [conditionalMatrix, conditionalExcess, h, Ne.symm h]
      ring
  unfold interactionForm
  simp_rw [hpoint, Finset.sum_sub_distrib]
  simp [squareEnergy]

theorem conditional_curvature (w : ι → ℝ) (R : ι → ι → ℝ) (θ : ℝ)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ θ)
    (x : ι → ℝ) :
    (1-θ)*squareEnergy x ≤ interactionForm (conditionalMatrix R) x := by
  rw [conditionalMatrix_form]
  apply weighted_budget_coercivity w (conditionalExcess R) θ hw
    (conditionalExcess_symmetric R hR)
  intro e
  rw [conditional_row_budget_erase]
  exact hrow e

theorem conditional_curvature_23_24 (w : ι → ℝ) (R : ι → ι → ℝ)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ 23/24)
    (x : ι → ℝ) :
    squareEnergy x/24 ≤ interactionForm (conditionalMatrix R) x := by
  have h := conditional_curvature w R (23/24) hw hR hrow x
  linarith

theorem conditional_schur (w : ι → ℝ) (R : ι → ι → ℝ) (θ m : ℝ)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ θ)
    (hm : 0 < m) (hcard : (Fintype.card ι : ℝ) ≤ m*(1-θ)) (x : ι → ℝ) :
    -interactionForm (conditionalMatrix R) x+(∑ e, x e)^2/m ≤ 0 := by
  have hc := conditional_curvature w R θ hw hR hrow x
  have hr := rank_one_le_energy (1-θ) m hm hcard x
  linarith

theorem offDiagonal_form_identity (R : ι → ι → ℝ) (x : ι → ℝ) :
    interactionForm (fun e f => if e = f then 0 else R e f) x =
      (∑ e, x e)^2-interactionForm (conditionalMatrix R) x := by
  have hpoint : ∀ e f, (if e = f then 0 else R e f)*x e*x f =
      x e*x f-conditionalMatrix R e f*x e*x f := by
    intro e f
    by_cases h : e = f
    · subst f
      simp [conditionalMatrix]
    · simp [conditionalMatrix, h]
      ring
  unfold interactionForm
  simp_rw [hpoint, Finset.sum_sub_distrib]
  congr 1
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

def conditionalHessianQuadratic (m : ℝ) (R : ι → ι → ℝ)
    (p : ι → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  m*(m-1)*t^2 + 2*(m-1)*t*(∑ e, p e*x e) +
    interactionForm (fun e f => if e = f then 0 else R e f) (fun e => p e*x e)

theorem conditionalHessian_completed_square (m : ℝ) (R : ι → ι → ℝ)
    (p : ι → ℝ) (t : ℝ) (x : ι → ℝ) (hm : m ≠ 0) :
    conditionalHessianQuadratic m R p t x =
      m*(m-1)*(t+(∑ e, p e*x e)/m)^2 -
      interactionForm (conditionalMatrix R) (fun e => p e*x e) +
      (∑ e, p e*x e)^2/m := by
  unfold conditionalHessianQuadratic
  rw [offDiagonal_form_identity]
  field_simp
  ring

theorem conditionalHessian_rank_one_bound (w : ι → ℝ) (R : ι → ι → ℝ)
    (θ m : ℝ) (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ θ)
    (hm : 0 < m) (hcard : (Fintype.card ι : ℝ) ≤ m*(1-θ))
    (p : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    conditionalHessianQuadratic m R p t x ≤
      m*(m-1)*(t+(∑ e, p e*x e)/m)^2 := by
  rw [conditionalHessian_completed_square m R p t x (ne_of_gt hm)]
  have hs := conditional_schur w R θ m hw hR hrow hm hcard (fun e => p e*x e)
  linarith

theorem conditionalHessian_nonpos_on_hyperplane (w : ι → ℝ) (R : ι → ι → ℝ)
    (θ m : ℝ) (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ θ)
    (hm : 0 < m) (hcard : (Fintype.card ι : ℝ) ≤ m*(1-θ))
    (p : ι → ℝ) (t : ℝ) (x : ι → ℝ) (hhyper : m*t+∑ e, p e*x e = 0) :
    conditionalHessianQuadratic m R p t x ≤ 0 := by
  have hz : t+(∑ e, p e*x e)/m = 0 := by
    have hm0 : m ≠ 0 := ne_of_gt hm
    field_simp
    linarith
  have h := conditionalHessian_rank_one_bound w R θ m hw hR hrow hm hcard p t x
  rw [hz] at h
  simpa using h

theorem conditionalHessian_no_positive_plane (w : ι → ℝ) (R : ι → ι → ℝ)
    (θ m : ℝ) (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ θ)
    (hm : 0 < m) (hcard : (Fintype.card ι : ℝ) ≤ m*(1-θ))
    (p : ι → ℝ) (t₁ t₂ : ℝ) (x₁ x₂ : ι → ℝ) :
    ¬ (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < conditionalHessianQuadratic m R p (a*t₁+b*t₂)
        (fun e => a*x₁ e+b*x₂ e)) := by
  intro hplane
  by_cases hu : m*t₁+∑ e, p e*x₁ e = 0
  · have hn := conditionalHessian_nonpos_on_hyperplane w R θ m hw hR hrow hm hcard
      p t₁ x₁ hu
    have hp := hplane 1 0 (Or.inl one_ne_zero)
    simp only [one_mul, zero_mul, add_zero] at hp
    linarith
  · let a : ℝ := m*t₂+∑ e, p e*x₂ e
    let b : ℝ := -(m*t₁+∑ e, p e*x₁ e)
    have hb : b ≠ 0 := neg_ne_zero.mpr hu
    have hsum : (∑ e, p e*(a*x₁ e+b*x₂ e)) =
        a*(∑ e, p e*x₁ e)+b*(∑ e, p e*x₂ e) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;> ring
    have hzero : m*(a*t₁+b*t₂)+∑ e, p e*(a*x₁ e+b*x₂ e) = 0 := by
      rw [hsum]
      dsimp [a, b]
      ring
    have hn := conditionalHessian_nonpos_on_hyperplane w R θ m hw hR hrow hm hcard
      p (a*t₁+b*t₂) (fun e => a*x₁ e+b*x₂ e) hzero
    have hp := hplane a b (Or.inr hb)
    linarith

theorem conditionalHessian_positive_axis (m : ℝ) (R : ι → ι → ℝ)
    (p : ι → ℝ) (hm : 1 < m) :
    0 < conditionalHessianQuadratic m R p 1 (fun _ => 0) := by
  simp only [conditionalHessianQuadratic, mul_zero, Finset.sum_const_zero,
    interactionForm, add_zero, one_pow, mul_one]
  exact mul_pos (by linarith) (by linarith)

omit [Fintype ι] [DecidableEq ι] in
theorem redirection_remaining_rank_bound (s r a : ℕ) (hr : r ≤ 2*s) (ha : a ≤ r) :
    ((r-a : ℕ) : ℝ) ≤ ((48*s-a : ℕ) : ℝ)*(1-(23/24 : ℝ)) := by
  have hra : a ≤ 48*s := by omega
  rw [Nat.cast_sub ha, Nat.cast_sub hra]
  have hr' : (r : ℝ) ≤ 2*(s : ℝ) := by exact_mod_cast hr
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  push_cast
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
theorem redirection_remaining_degree_gt_one (s r a : ℕ)
    (hs : 1 ≤ s) (hr : r ≤ 2*s) (ha : a ≤ r) :
    1 < ((48*s-a : ℕ) : ℝ) := by
  have hnat : 1 < 48*s-a := by omega
  exact_mod_cast hnat

theorem redirection_conditional_schur (w : ι → ℝ) (R : ι → ι → ℝ)
    (s r a : ℕ) (hs : 1 ≤ s) (hr : r ≤ 2*s) (ha : a ≤ r)
    (hcard : Fintype.card ι ≤ r-a)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ 23/24)
    (x : ι → ℝ) :
    -interactionForm (conditionalMatrix R) x+
      (∑ e, x e)^2/((48*s-a : ℕ) : ℝ) ≤ 0 := by
  have hm := redirection_remaining_degree_gt_one s r a hs hr ha
  have hc : (Fintype.card ι : ℝ) ≤ ((48*s-a : ℕ) : ℝ)*(1-(23/24 : ℝ)) := by
    have hcard' : (Fintype.card ι : ℝ) ≤ ((r-a : ℕ) : ℝ) := by exact_mod_cast hcard
    exact hcard'.trans (redirection_remaining_rank_bound s r a hr ha)
  exact conditional_schur w R (23/24) ((48*s-a : ℕ) : ℝ) hw hR hrow (by linarith) hc x

theorem redirection_conditionalHessian_bound (w : ι → ℝ) (R : ι → ι → ℝ)
    (s r a : ℕ) (hs : 1 ≤ s) (hr : r ≤ 2*s) (ha : a ≤ r)
    (hcard : Fintype.card ι ≤ r-a)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ 23/24)
    (p : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    conditionalHessianQuadratic ((48*s-a : ℕ) : ℝ) R p t x ≤
      ((48*s-a : ℕ) : ℝ)*(((48*s-a : ℕ) : ℝ)-1)*
        (t+(∑ e, p e*x e)/((48*s-a : ℕ) : ℝ))^2 := by
  have hm := redirection_remaining_degree_gt_one s r a hs hr ha
  rw [conditionalHessian_completed_square _ R p t x (by linarith)]
  have hschur := redirection_conditional_schur w R s r a hs hr ha hcard hw hR hrow
    (fun e => p e*x e)
  linarith

theorem redirection_conditionalHessian_no_positive_plane
    (w : ι → ℝ) (R : ι → ι → ℝ)
    (s r a : ℕ) (hs : 1 ≤ s) (hr : r ≤ 2*s) (ha : a ≤ r)
    (hcard : Fintype.card ι ≤ r-a)
    (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f-1| * (w f/w e)) ≤ 23/24)
    (p : ι → ℝ) (t₁ t₂ : ℝ) (x₁ x₂ : ι → ℝ) :
    ¬ (∀ u v : ℝ, u ≠ 0 ∨ v ≠ 0 →
      0 < conditionalHessianQuadratic ((48*s-a : ℕ) : ℝ) R p (u*t₁+v*t₂)
        (fun e => u*x₁ e+v*x₂ e)) := by
  have hm := redirection_remaining_degree_gt_one s r a hs hr ha
  have hc : (Fintype.card ι : ℝ) ≤ ((48*s-a : ℕ) : ℝ)*(1-(23/24 : ℝ)) := by
    have hcard' : (Fintype.card ι : ℝ) ≤ ((r-a : ℕ) : ℝ) := by exact_mod_cast hcard
    exact hcard'.trans (redirection_remaining_rank_bound s r a hr ha)
  exact conditionalHessian_no_positive_plane w R (23/24) ((48*s-a : ℕ) : ℝ)
    hw hR hrow (by linarith) hc p t₁ t₂ x₁ x₂

end PoissonReserve.R017
