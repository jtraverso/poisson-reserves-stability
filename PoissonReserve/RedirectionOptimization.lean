module

public import PoissonReserve.ProfileOptimization
public import Mathlib.Tactic.FieldSimp

/-!
# R016 scalar and local quadratic certificates

The definitions below are rational expressions. Theorems certify their
displayed scalar implications, local quadratic forms, and finite product
comparison. They do not instantiate the probabilistic repair construction
or assert a general Lorentzian theorem as an axiom.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve.R016

def gainFactor (d : ℝ) : ℝ := 1 - 1/d - 3/(8*d*(d-2))

def redirectionMarginal (d h : ℝ) : ℝ :=
  1/6 - 1/(24*d) + h/18 * gainFactor d

def endpointMarginal (d : ℝ) : ℝ :=
  2/9 - 7/(72*d) - 1/(48*d*(d-2))

theorem endpoint_identity (d : ℝ) (hd : d ≠ 0) (hd2 : d-2 ≠ 0) :
    redirectionMarginal d 1 = endpointMarginal d := by
  unfold redirectionMarginal endpointMarginal gainFactor
  field_simp
  ring

theorem gain_gap_identity (d : ℝ) (hd : d ≠ 0) (hd2 : d-2 ≠ 0) :
    40*d*(d-2)*(gainFactor d-31/40) = (d-5)*(9*d-13) := by
  unfold gainFactor
  field_simp
  ring

theorem gain_lower_bound (d : ℝ) (hd : 5 ≤ d) : 31/40 ≤ gainFactor d := by
  have hd0 : d ≠ 0 := by linarith
  have hd2 : d-2 ≠ 0 := by linarith
  have hdpos : 0 < d := by linarith
  have hd2pos : 0 < d-2 := by linarith
  have hp : 0 < 40*d*(d-2) := by positivity
  have hg := mul_nonneg (by linarith : 0 ≤ d-5) (by linarith : 0 ≤ 9*d-13)
  apply le_of_mul_le_mul_left (a := 40*d*(d-2)) _ hp
  nlinarith [gain_gap_identity d hd0 hd2]

theorem marginal_monotone (d h h' : ℝ) (hd : 5 ≤ d) (hh : h ≤ h') :
    redirectionMarginal d h ≤ redirectionMarginal d h' := by
  have hg : 0 ≤ gainFactor d := le_trans (by norm_num) (gain_lower_bound d hd)
  unfold redirectionMarginal
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) hg]

theorem expected_increment_identity (s d h h' : ℝ) :
    6*s*(redirectionMarginal d h' - redirectionMarginal d h) =
      s*(h'-h)/3 * gainFactor d := by
  unfold redirectionMarginal
  ring

theorem endpoint_gap_identity (d : ℝ) (hd : d ≠ 0) (hd2 : d-2 ≠ 0) :
    144*d*(d-2)*(endpointMarginal d-29/144) = (d-5)*(3*d-5) := by
  unfold endpointMarginal
  field_simp
  ring

theorem endpoint_uniform_lower (d : ℝ) (hd : 5 ≤ d) :
    29/144 ≤ endpointMarginal d := by
  have hd0 : d ≠ 0 := by linarith
  have hd2 : d-2 ≠ 0 := by linarith
  have hdpos : 0 < d := by linarith
  have hd2pos : 0 < d-2 := by linarith
  have hp : 0 < 144*d*(d-2) := by positivity
  have hg := mul_nonneg (by linarith : 0 ≤ d-5) (by linarith : 0 ≤ 3*d-5)
  apply le_of_mul_le_mul_left (a := 144*d*(d-2)) _ hp
  nlinarith [endpoint_gap_identity d hd0 hd2]

theorem endpoint_sharp_scalar : endpointMarginal 5 = 29/144 := by
  norm_num [endpointMarginal]

def ooCorrelation (a : ℝ) : ℝ := (1/2+4*a-a^2)/(1+a)^2
def inflatedCorrelation (a : ℝ) : ℝ := a+a^2/2

theorem oo_small_gap_identity (a : ℝ) :
    97*(1+a)^2 - 169*(1/2+4*a-a^2) = (1-38*a)*(25/2-7*a) := by ring

theorem oo_small_bound (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1/38) :
    ooCorrelation a ≤ 97/169 := by
  have hp := mul_nonneg (by linarith : 0 ≤ 1-38*a) (by linarith : 0 ≤ 25/2-7*a)
  unfold ooCorrelation
  apply (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < 1+a))).2
  nlinarith [oo_small_gap_identity a]

theorem oi_small_bound (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1/38) :
    3*a/(1+a) ≤ 1/13 := by
  apply (div_le_iff₀ (by positivity : 0 < 1+a)).2
  linarith

theorem ii_small_bound (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1/38) :
    9*a^2/(1+a)^2 ≤ 1/169 := by
  have hp := mul_nonneg (by linarith : 0 ≤ 1-38*a) (by positivity : 0 ≤ 1+40*a)
  apply (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < 1+a))).2
  nlinarith

theorem inflated_monotone (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    inflatedCorrelation a ≤ inflatedCorrelation b := by
  unfold inflatedCorrelation
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ b+a)]

theorem inflated_small_constants :
    inflatedCorrelation (1/38) = 77/2888 ∧
    inflatedCorrelation (1/13) = 27/338 := by
  norm_num [inflatedCorrelation]

theorem local_budget_constants :
    (97/169 : ℝ) ≤ 29/50 ∧
    (1/169 : ℝ) ≤ 1/50 ∧
    (2/361 : ℝ) ≤ 1/50 ∧
    (27/338 : ℝ)^2 ≤ (29/50)*(1/50) ∧
    2*(77/2888 : ℝ)^2 ≤ (29/50-1/2)*(1/50) ∧
    2*(77/2888 : ℝ)^2 ≤ (29/50)*(1/50-1/361) := by norm_num

theorem quadratic_psd (u v w x y : ℝ) (hu : 0 < u) (hdet : w^2 ≤ u*v) :
    0 ≤ u*x^2+v*y^2-2*w*x*y := by
  apply nonneg_of_mul_nonneg_right (a := u) _ hu
  have hp := mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y)
  nlinarith [sq_nonneg (u*x-w*y)]

theorem ooi_psd (u v c w x y z : ℝ)
    (huc : c < u) (hplus : 0 ≤ u+c) (hdet : 2*w^2 ≤ (u-c)*v) :
    0 ≤ u*(x^2+y^2)+v*z^2-2*c*x*y-2*w*(x+y)*z := by
  have hq := quadratic_psd ((u-c)/2) v w (x+y) z (by linarith) (by nlinarith)
  have hp := mul_nonneg (by linarith : 0 ≤ (u+c)/2) (sq_nonneg (x-y))
  nlinarith

theorem oii_psd (u v c w x y z : ℝ)
    (hu : 0 < u) (hplus : 0 ≤ v+c) (hdet : 2*w^2 ≤ u*(v-c)) :
    0 ≤ u*x^2+v*(y^2+z^2)-2*c*y*z-2*w*x*(y+z) := by
  have hq := quadratic_psd u ((v-c)/2) w x (y+z) hu (by nlinarith)
  have hp := mul_nonneg (by linarith : 0 ≤ (v+c)/2) (sq_nonneg (y-z))
  nlinarith

theorem iii_psd (v c x y z : ℝ) (hc : 0 ≤ c) (hbudget : 2*c ≤ v) :
    0 ≤ v*(x^2+y^2+z^2)-2*c*(x*y+x*z+y*z) := by
  have hp := mul_nonneg (by linarith : 0 ≤ v-2*c)
    (by positivity : 0 ≤ x^2+y^2+z^2)
  have hxy := mul_nonneg hc (sq_nonneg (x-y))
  have hxz := mul_nonneg hc (sq_nonneg (x-z))
  have hyz := mul_nonneg hc (sq_nonneg (y-z))
  nlinarith

theorem local_ooi_safe (x y z : ℝ) :
    0 ≤ (29/50)*(x^2+y^2)+(1/50)*z^2-x*y-2*(77/2888)*(x+y)*z := by
  have h := ooi_psd (29/50) (1/50) (1/2) (77/2888) x y z
    (by norm_num) (by norm_num) (by norm_num)
  nlinarith

theorem local_oii_safe (x y z : ℝ) :
    0 ≤ (29/50)*x^2+(1/50)*(y^2+z^2)-2*(1/361)*y*z-2*(77/2888)*x*(y+z) := by
  exact oii_psd (29/50) (1/50) (1/361) (77/2888) x y z
    (by norm_num) (by norm_num) (by norm_num)

theorem local_iii_safe (x y z : ℝ) :
    0 ≤ (1/50)*(x^2+y^2+z^2)-2*(1/361)*(x*y+x*z+y*z) := by
  exact iii_psd (1/50) (1/361) x y z (by norm_num) (by norm_num)

theorem profile_factor_split_identity (g0 g1 ell : ℝ) :
    (1-ell*(g0-g1))*(1-ell*g1)-(1-ell*g0) = ell^2*g1*(g0-g1) := by ring

theorem profile_factor_split (g0 g1 ell : ℝ) (hg1 : 0 ≤ g1) (horder : g1 ≤ g0) :
    1-ell*g0 ≤ (1-ell*(g0-g1))*(1-ell*g1) := by
  have hp := mul_nonneg (mul_nonneg (sq_nonneg ell) hg1) (sub_nonneg.mpr horder)
  linarith [profile_factor_split_identity g0 g1 ell]

theorem profile_product_split (g0 g1 : ℝ) (j : ℕ)
    (hg1 : 0 ≤ g1) (horder : g1 ≤ g0) (hj : (j : ℝ)*g0 ≤ 1) :
    degreeProfile g0 j ≤ degreeProfile (g0-g1) j * degreeProfile g1 j := by
  unfold degreeProfile
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro ell hell
    exact degreeProfile_factor_nonneg g0 j ell (by linarith) hj
      (Nat.le_of_lt (Finset.mem_range.mp hell))
  · intro ell _
    exact profile_factor_split g0 g1 ell hg1 horder

theorem profile400_general_threshold (s : ℝ) (hs : s ≠ 0) :
    (1/(48*s)-1/(400*s))/2 = 11/(1200*s) := by
  field_simp
  ring

theorem profile400_small_threshold (s : ℝ) (hs : s ≠ 0) :
    (1/(24*s)-1/(400*s))/2 = 47/(2400*s) := by
  field_simp
  ring

theorem profile400_one_threshold :
    ((1-(1/4))/(1-(1/400)) : ℝ) = 100/133 := by norm_num

theorem profile400_density_half (s gamma delta : ℝ) (hs : 0 < s)
    (hg : 1/(400*s) ≤ gamma) (hd : delta ≤ 1/(2400*s)) :
    1/(800*s) ≤ gamma-3*delta := by
  have heq : 1/(400*s)-3*(1/(2400*s)) = 1/(800*s) := by
    field_simp
    ring
  linarith

theorem redirection_numerator_identity (d h : ℝ)
    (hd : d ≠ 0) (hd2 : d-2 ≠ 0) :
    redirectionMarginal d h =
      (6*(d-2)*(4*d-1)+h*(8*(d-1)*(d-2)-3))/(144*d*(d-2)) := by
  unfold redirectionMarginal gainFactor
  field_simp
  ring

theorem retention_q_identity (A d : ℝ) (hA : A ≠ 0) :
    1-(d-3)/A = (A-d+3)/A := by
  field_simp
  ring

theorem retention_eta_identity (A B : ℝ) (hA : A ≠ 0) :
    4*(B/A)/(3+B/A) = 4*B/(3*A+B) := by
  field_simp

theorem tilted_intensity_identity (B C h : ℝ) (hC : C ≠ 0) :
    (3+(4*B/C)*h)/18 = (3*C+4*B*h)/(18*C) := by
  field_simp

theorem compensated_ratio_identity (A B C D R V : ℝ)
    (hA : A ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hV : V ≠ 0)
    (hAB : 3*A^2+B^2 ≠ 0) :
    (R/(144*D))^2 / (((3+(B/A)^2)/4)*(V/(18*C))^2) =
      R^2*A^2*C^2/(16*D^2*(3*A^2+B^2)*V^2) := by
  field_simp
  ring

end PoissonReserve.R016
