module

public import PoissonReserve.Maclaurin
public import PoissonReserve.RedirectionOptimization


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem three_minus_profile_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    x * (1 - x) * (3 - x) ≤ 2/3 := by
  have hxy : 0 ≤ x * (1 - x) := mul_nonneg hx (sub_nonneg.mpr hx1)
  by_cases hx3 : x ≤ 1/3
  · have hquad : x * (1 - x) ≤ 2/9 := by
      nlinarith [mul_nonneg (show 0 ≤ 1/3 - x by linarith) (show 0 ≤ 2/3 - x by linarith)]
    have hh := mul_le_mul_of_nonneg_left (show 3 - x ≤ 3 by linarith) hxy
    nlinarith
  · have hquad : x * (1 - x) ≤ 1/4 := by nlinarith [sq_nonneg (x - 1/2)]
    have hh := mul_le_mul_of_nonneg_left (show 3 - x ≤ 8/3 by linarith) hxy
    nlinarith

theorem two_block_degree_three_activity_bound (a b e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hsum : a + b + e + f = 1) :
    6 * ((81/32) * e * f * (a + b) + (27/16) * a * b * (e + f)) ≤ 27/32 := by
  have hx : 0 ≤ a + b := add_nonneg ha hb
  have hy : 0 ≤ e + f := add_nonneg he hf
  have hab : a * b ≤ (a + b) ^ 2 / 4 := by nlinarith [sq_nonneg (a - b)]
  have hef : e * f ≤ (e + f) ^ 2 / 4 := by nlinarith [sq_nonneg (e - f)]
  have h1 := mul_le_mul_of_nonneg_right hab hy
  have h2 := mul_le_mul_of_nonneg_right hef hx
  have hbound := three_minus_profile_bound (a + b) hx (by linarith)
  have hxy : e + f = 1 - (a + b) := by linarith
  rw [hxy] at h1 h2
  nlinarith

theorem two_block_degree_four_activity_bound (a b e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hsum : a + b + e + f = 1) :
    24 * (81/16) * a * b * e * f ≤ 243/512 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hef : 0 ≤ e * f := mul_nonneg he hf
  have hab' : a * b ≤ (a + b) ^ 2 / 4 := by nlinarith [sq_nonneg (a - b)]
  have hef' : e * f ≤ (e + f) ^ 2 / 4 := by nlinarith [sq_nonneg (e - f)]
  have hprod := mul_le_mul hab' hef' hef (by positivity : 0 ≤ (a + b) ^ 2 / 4)
  have hxy : 0 ≤ (a + b) * (e + f) := mul_nonneg (add_nonneg ha hb) (add_nonneg he hf)
  have hxy1 : (a + b) * (e + f) ≤ 1/4 := by nlinarith [sq_nonneg (a + b - (e + f))]
  have hsq := pow_le_pow_left₀ hxy hxy1 2
  nlinarith

theorem one_block_pair_activity_bound (a b : ℝ) :
    2 * (3/2) * a * b ≤ (3/4) * (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem small_profiles_below_degree_factors :
    (27/32 : ℝ) ≤ degreeProfile (1/48) 3 ∧
    (243/512 : ℝ) ≤ degreeProfile (1/48) 4 := by
  norm_num [degreeProfile, Finset.prod_range_succ]

end PoissonReserve.R019
