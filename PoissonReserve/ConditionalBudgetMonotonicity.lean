module

public import PoissonReserve.ConditionalRowBudget


@[expose] public section

noncomputable section
namespace PoissonReserve.R019
open R018

theorem linear_fraction_monotone (c k h t : ℝ) (hc : 0 < c) (hk : 0 ≤ k)
    (h0 : 0 ≤ h) (ht : h ≤ t) : h/(c+k*h) ≤ t/(c+k*t) := by
  have t0 : 0 ≤ t := h0.trans ht
  apply (div_le_div_iff₀ (by positivity : 0 < c+k*h) (by positivity : 0 < c+k*t)).2
  nlinarith

theorem linear_fraction_square_monotone (c k h t : ℝ) (hc : 0 < c) (hk : 0 ≤ k)
    (h0 : 0 ≤ h) (ht : h ≤ t) : h^2/(c+k*h)^2 ≤ t^2/(c+k*t)^2 := by
  have hl := linear_fraction_monotone c k h t hc hk h0 ht
  have hn : 0 ≤ h/(c+k*h) := by positivity
  rw [← div_pow, ← div_pow]
  exact sq_le_sq₀ hn (hn.trans hl) |>.mpr hl

theorem conditionalOO_monotone (i : PinType) (h t : ℝ) (h0 : 0 ≤ h) (ht : h ≤ t) :
    conditionalOO i h ≤ conditionalOO i t := by
  fin_cases i <;> norm_num [conditionalOO]
  have ht0 : 0 ≤ t := h0.trans ht
  have hsq : (2+h)^2 ≤ (2+t)^2 := by nlinarith
  have hi : 2/(2+t)^2 ≤ 2/(2+h)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
  linarith

theorem conditionalOI_monotone (i : PinType) (h t : ℝ)
    (h0 : 0 ≤ h) (ht : h ≤ t) (t1 : t ≤ 1) :
    conditionalOI i h ≤ conditionalOI i t := by
  have t0 : 0 ≤ t := h0.trans ht
  fin_cases i <;> norm_num [conditionalOI]
  · convert linear_fraction_monotone 6 2 h t (by norm_num) (by norm_num) h0 ht using 1 <;> ring
  · apply (div_le_div_iff₀ (by positivity : 0 < 6*(1+h/2)*(1+2*h/3))
      (by positivity : 0 < 6*(1+t/2)*(1+2*t/3))).2
    have hmul : h*t ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) t0]
    have hp : 0 ≤ (t-h)*(6-2*h*t) := mul_nonneg (sub_nonneg.mpr ht) (by nlinarith)
    nlinarith
  · simpa using linear_fraction_monotone 2 1 h t (by norm_num) (by norm_num) h0 ht

theorem conditionalII_monotone (i : PinType) (h t : ℝ) (h0 : 0 ≤ h) (ht : h ≤ t) :
    conditionalII i h ≤ conditionalII i t := by
  fin_cases i <;> norm_num [conditionalII]
  · simpa using linear_fraction_square_monotone 3 1 h t (by norm_num) (by norm_num) h0 ht
  · exact linear_fraction_square_monotone 3 2 h t (by norm_num) (by norm_num) h0 ht
  · simpa using linear_fraction_square_monotone 2 1 h t (by norm_num) (by norm_num) h0 ht

theorem conditionalIncidenceBudget_monotone (i j : PinType) (o z y v q : ℕ)
    (h t : ℝ) (h0 : 0 ≤ h) (ht : h ≤ t) (t1 : t ≤ 1)
    (hadm : IncidenceAdmissible i j o z y v q) :
    conditionalIncidenceBudget i j o z y v q h ≤ conditionalIncidenceBudget i j o z y v q t := by
  have h1 : h ≤ 1 := ht.trans t1
  have hO := conditionalOO_monotone i h t h0 ht
  have hC := conditionalOI_monotone i h t h0 ht t1
  have hCj := conditionalOI_monotone j h t h0 ht t1
  have hDj := conditionalII_monotone j h t h0 ht
  have hCn := (conditionalOI_bounds i h h0 h1).1
  have hCjn := (conditionalOI_bounds j h h0 h1).1
  have hwi : 0 < (optimizedWeight i : ℝ) := by exact_mod_cast (optimized_weight_bounds i).1
  have hwj : 0 ≤ (optimizedWeight j : ℝ) := by exact_mod_cast le_of_lt (optimized_weight_bounds j).1
  have hzq : (0 : ℝ) ≤ (z : ℝ)-q := by
    apply sub_nonneg.mpr
    exact_mod_cast hadm.2.2.2.2.1
  have hyq : (0 : ℝ) ≤ (y : ℝ)-q := by
    apply sub_nonneg.mpr
    exact_mod_cast hadm.2.2.2.2.2
  unfold conditionalIncidenceBudget
  gcongr
  linarith

theorem localIncidenceBudgetBound_of_upper_time (h t θ : ℝ)
    (h0 : 0 ≤ h) (ht : h ≤ t) (t1 : t ≤ 1)
    (hbound : LocalIncidenceBudgetBound t θ) : LocalIncidenceBudgetBound h θ := by
  intro i j o z y v q hadm
  exact (conditionalIncidenceBudget_monotone i j o z y v q h t h0 ht t1 hadm).trans
    (hbound i j o z y v q hadm)

end PoissonReserve.R019
