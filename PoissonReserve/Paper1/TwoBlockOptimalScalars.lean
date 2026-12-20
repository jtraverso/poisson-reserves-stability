module

public import PoissonReserve.Paper1.TwoSevenLayout

@[expose] public section

/-! Scalar bounds for the optimal reserve at two blocks and bank parameter seven. -/

namespace PoissonReserve.Paper1

noncomputable def twoBlockOptimalReserve : ℝ := 22425197419 / 365142833064

theorem optimalReserve_deg3_three (p x y z : ℝ) (hp : 0 ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    6 * (27 / 10 * p ^ 3 * (x * y * z)) ≤
      degreeProfile twoBlockOptimalReserve 3 * p ^ 3 * (x + y + z) ^ 3 := by
  apply deg3_three_ineq _ _ _ _ _ hx hy hz (by positivity)
  have h : (2 * (27 / 10) : ℝ) ≤ 9 * degreeProfile twoBlockOptimalReserve 3 := by
    norm_num [degreeProfile, twoBlockOptimalReserve, Finset.prod_range_succ]
  nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hp 3)]

theorem optimalReserve_deg3_four (p u e v f : ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (he : 0 ≤ e) (hv : 0 ≤ v) (hf : 0 ≤ f) :
    6 * (44 / 25 * p ^ 3 * (u * v * (e + f)) + 127 / 50 * p ^ 3 * (e * f * (u + v))) ≤
      degreeProfile twoBlockOptimalReserve 3 * p ^ 3 * (u + e + v + f) ^ 3 := by
  let a := u + v
  let b := e + f
  let s := a + b
  have ha : 0 ≤ a := add_nonneg hu hv
  have hb : 0 ≤ b := add_nonneg he hf
  have hs : 0 ≤ s := add_nonneg ha hb
  have hsum : u + e + v + f = s := by dsimp [a, b, s]; ring
  rw [hsum]
  have huv : u * v ≤ a ^ 2 / 4 := by dsimp [a]; nlinarith [sq_nonneg (u - v)]
  have hef : e * f ≤ b ^ 2 / 4 := by dsimp [b]; nlinarith [sq_nonneg (e - f)]
  have hcubic : 6 * (44 / 25 * (a ^ 2 / 4 * b) + 127 / 50 * (b ^ 2 / 4 * a)) ≤
      41 / 50 * s ^ 3 := by
    have hcoef : 0 ≤ 14157 / 4000 * s - 117 / 100 * a := by
      change 0 ≤ 14157 / 4000 * (a + b) - 117 / 100 * a
      linarith
    have h := add_nonneg (mul_nonneg (by positivity : 0 ≤ (10183 / 1600000 : ℝ)) (pow_nonneg hs 3))
      (add_nonneg (mul_nonneg (by positivity : 0 ≤ 1551 / 4000 * s) (sq_nonneg (a - s / 2)))
        (mul_nonneg hcoef (sq_nonneg (a - 9 / 20 * s))))
    dsimp only [s] at h ⊢
    nlinarith only [h]
  have hprofile : (41 / 50 : ℝ) ≤ degreeProfile twoBlockOptimalReserve 3 := by
    norm_num [degreeProfile, twoBlockOptimalReserve, Finset.prod_range_succ]
  have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp 3
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huv hb)
    (by positivity : 0 ≤ 44 / 25 * p ^ 3)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hef ha)
    (by positivity : 0 ≤ 127 / 50 * p ^ 3)
  change 6 * (44 / 25 * p ^ 3 * (u * v * b) + 127 / 50 * p ^ 3 * (e * f * a)) ≤ _
  nlinarith only [h1, h2, mul_le_mul_of_nonneg_left hcubic hp3,
    mul_le_mul_of_nonneg_right hprofile (mul_nonneg hp3 (pow_nonneg hs 3))]

theorem optimalReserve_deg4_four (p u e v f : ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (he : 0 ≤ e) (hv : 0 ≤ v) (hf : 0 ≤ f) :
    24 * (26 / 5 * p ^ 4 * (u * e * v * f)) ≤
      degreeProfile twoBlockOptimalReserve 4 * p ^ 4 * (u + e + v + f) ^ 4 := by
  apply deg4_four_ineq _ _ _ _ _ _ hu he hv hf (by positivity)
  have h : (3 * (26 / 5) : ℝ) ≤ 32 * degreeProfile twoBlockOptimalReserve 4 := by
    norm_num [degreeProfile, twoBlockOptimalReserve, Finset.prod_range_succ]
  nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hp 4)]

end PoissonReserve.Paper1
