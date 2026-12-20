module

public import PoissonReserve.Paper1.TwoBlockOptimalQuadratic
public import PoissonReserve.Paper1.TwoBlockOptimalScalars

@[expose] public section

/-! Bernstein certificates for the proposed pair polynomials on the rank-four layout.

The variables `u, e, v, f` are loads on the private and shared edges of the two blocks,
respectively. The exact-inclusion identities identifying the pair polynomials with the laws
are separate from these scalar inequalities.
-/

namespace PoissonReserve.Paper1

noncomputable def powerBernsteinTwo (a b c : ℝ) : Fin 3 → ℝ := ![a, a + b / 2, a + b + c]

theorem bernsteinTwo_power (t a b c : ℝ) :
    bernsteinTwo t (powerBernsteinTwo a b c) = a + b * t + c * t ^ 2 := by
  simp [bernsteinTwo, powerBernsteinTwo]
  ring

theorem rescue_four_pair_polynomials (t u e v f : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) (he : 0 ≤ e) (hv : 0 ≤ v) (hf : 0 ≤ f) :
    2 * ((1961 / 30240 + 5003 / 2047680 * t + 1 / 44793 * t ^ 2) * (u * e + v * f) +
      (20929 / 483840 + 4757 / 2866752 * t + 605 / 37745568 * t ^ 2) * (u * v) +
      (15553 / 322560 + 27857 / 19111680 * t + 1 / 89586 * t ^ 2) * (u * f + e * v) +
      (17351 / 322560 + 1 / 840 * t + 1 / 80640 * t ^ 2) * (e * f)) ≤
      (1 - twoBlockOptimalReserve) * (349 / 1680 + t / 252) ^ 2 * (u + e + v + f) ^ 2 := by
  let s := powerBernsteinTwo (1961 / 30240) (5003 / 2047680) (1 / 44793)
  let pp := powerBernsteinTwo (20929 / 483840) (4757 / 2866752) (605 / 37745568)
  let ps := powerBernsteinTwo (15553 / 322560) (27857 / 19111680) (1 / 89586)
  let ss := powerBernsteinTwo (17351 / 322560) (1 / 840) (1 / 80640)
  let g := 1 - twoBlockOptimalReserve
  let a : ℝ := 349 / 1680
  let b : ℝ := 1 / 252
  let k := powerBernsteinTwo (g * a ^ 2) (g * 2 * a * b) (g * b ^ 2)
  have hk : bernsteinTwo t k = g * (a + t / 252) ^ 2 := by
    dsimp only [k]
    rw [bernsteinTwo_power]
    dsimp [b]
    ring
  have h := deg2_four_bernstein s pp ps ss k t u e v f ht0 ht1 hu he hv hf
    (by intro i; fin_cases i <;> norm_num [pp, powerBernsteinTwo])
    (by intro i; fin_cases i <;> norm_num [ss, powerBernsteinTwo])
    (by intro i; fin_cases i <;> norm_num [s, ps, pp, ss, powerBernsteinTwo])
    (by intro i; fin_cases i <;> norm_num [k, pp, g, a, b, twoBlockOptimalReserve, powerBernsteinTwo])
    (by intro i; fin_cases i <;>
      norm_num [k, s, ps, pp, ss, g, a, b, twoBlockOptimalReserve, powerBernsteinTwo])
  rw [hk] at h
  simpa only [s, pp, ps, ss, bernsteinTwo_power, g, a] using h

theorem redirection_four_pair_polynomials (t u e v f : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) (he : 0 ≤ e) (hv : 0 ≤ v) (hf : 0 ≤ f) :
    2 * ((131 / 3360 + 113 / 5040 * t + 13 / 3780 * t ^ 2) * (u * e + v * f) +
      (521 / 20160 + 131 / 8640 * t + 121 / 53760 * t ^ 2) * (u * v) +
      (521 / 20160 + 383 / 20160 * t + 121 / 35840 * t ^ 2) * (u * f + e * v) +
      (521 / 20160 + 41 / 1792 * t + 109 / 21504 * t ^ 2) * (e * f)) ≤
      (1 - twoBlockOptimalReserve) * (9 / 56 + 79 * t / 1680) ^ 2 * (u + e + v + f) ^ 2 := by
  let s := powerBernsteinTwo (131 / 3360) (113 / 5040) (13 / 3780)
  let pp := powerBernsteinTwo (521 / 20160) (131 / 8640) (121 / 53760)
  let ps := powerBernsteinTwo (521 / 20160) (383 / 20160) (121 / 35840)
  let ss := powerBernsteinTwo (521 / 20160) (41 / 1792) (109 / 21504)
  let g := 1 - twoBlockOptimalReserve
  let a : ℝ := 9 / 56
  let b : ℝ := 79 / 1680
  let k := powerBernsteinTwo (g * a ^ 2) (g * 2 * a * b) (g * b ^ 2)
  have hk : bernsteinTwo t k = g * (a + 79 * t / 1680) ^ 2 := by
    dsimp only [k]
    rw [bernsteinTwo_power]
    dsimp [b]
    ring
  have h := deg2_four_bernstein s pp ps ss k t u e v f ht0 ht1 hu he hv hf
    (by intro i; fin_cases i <;> norm_num [pp, powerBernsteinTwo])
    (by intro i; fin_cases i <;> norm_num [ss, powerBernsteinTwo])
    (by intro i; fin_cases i <;> norm_num [s, ps, pp, ss, powerBernsteinTwo])
    (by intro i; fin_cases i <;> norm_num [k, pp, g, a, b, twoBlockOptimalReserve, powerBernsteinTwo])
    (by intro i; fin_cases i <;>
      norm_num [k, s, ps, pp, ss, g, a, b, twoBlockOptimalReserve, powerBernsteinTwo])
  rw [hk] at h
  simpa only [s, pp, ps, ss, bernsteinTwo_power, g, a] using h

theorem rescue_four_pair_polynomials_at_witness :
    2 * ((1961 / 30240 : ℝ) * (57358 * 67553 + 57358 * 67553) +
      20929 / 483840 * (57358 * 57358) + 15553 / 322560 * (57358 * 67553 + 67553 * 57358) +
      17351 / 322560 * (67553 * 67553)) =
      (1 - twoBlockOptimalReserve) * (349 / 1680) ^ 2 * (57358 + 67553 + 57358 + 67553) ^ 2 := by
  norm_num [twoBlockOptimalReserve]

end PoissonReserve.Paper1
