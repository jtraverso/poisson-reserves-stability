module

public import PoissonReserve.Paper1.TwoSevenLayout

@[expose] public section

/-! The rank-four degree-two inequality from three Bernstein coefficient certificates. -/

namespace PoissonReserve.Paper1

noncomputable def bernsteinTwo (t : ℝ) (a : Fin 3 → ℝ) : ℝ :=
  (1 - t) ^ 2 * a 0 + 2 * t * (1 - t) * a 1 + t ^ 2 * a 2

theorem deg2_four_bernstein (s pp ps ss k : Fin 3 → ℝ) (t u e v f : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) (he : 0 ≤ e) (hv : 0 ≤ v) (hf : 0 ≤ f)
    (hpp : ∀ i, 0 ≤ pp i) (hss : ∀ i, 0 ≤ ss i)
    (hy : ∀ i, (s i - ps i) ^ 2 ≤ pp i * ss i)
    (ha : ∀ i, 0 < 4 * k i - 2 * pp i)
    (hc : ∀ i, (4 * k i - 2 * (s i + ps i)) ^ 2 ≤
      (4 * k i - 2 * pp i) * (4 * k i - 2 * ss i)) :
    2 * (bernsteinTwo t s * (u * e + v * f) + bernsteinTwo t pp * (u * v) +
      bernsteinTwo t ps * (u * f + e * v) + bernsteinTwo t ss * (e * f)) ≤
      bernsteinTwo t k * (u + e + v + f) ^ 2 := by
  have h := fun i => deg2_four_ineq (s i) (pp i) (ps i) (ss i) (k i) u e v f hu he hv hf
    (hpp i) (hss i) (hy i) (ha i) (hc i)
  have h0 := mul_le_mul_of_nonneg_left (h 0) (sq_nonneg (1 - t))
  have h1 := mul_le_mul_of_nonneg_left (h 1) (by positivity : 0 ≤ 2 * t * (1 - t))
  have h2 := mul_le_mul_of_nonneg_left (h 2) (sq_nonneg t)
  unfold bernsteinTwo
  linarith only [h0, h1, h2]

end PoissonReserve.Paper1
