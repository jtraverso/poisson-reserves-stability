module

public import PoissonReserve.RescueScalarDefinitions
public import PoissonReserve.BinomialParameterMonotonicity


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

/-- Positive affine ratios are ordered on the whole real interval. -/
theorem affine_ratio_endpoint (p b u v t : ℝ) (hp : 0 < p) (hu : 0 ≤ u)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hcross : u * b ≤ v * p) :
    (b + t * v) / (p + t * u) ≤ (b + v) / (p + u) := by
  have hd : 0 < p + t * u := by positivity
  have hd1 : 0 < p + u := by positivity
  apply (div_le_div_iff₀ hd hd1).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hcross)]

/-- The variance quotient is controlled by the endpoint without differentiating. -/
theorem variance_ratio_endpoint (a c g t : ℝ) (hc : 0 ≤ c) (hg : 0 < g)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hgap : a ^ 2 * (g / 2 + c / 16) ≤ c * g ^ 2) :
    (a ^ 2 + t ^ 2 * c ^ 2) / (g + t * c / 4) ^ 2 ≤
      (a ^ 2 + c ^ 2) / (g + c / 4) ^ 2 := by
  have hd : 0 < (g + t * c / 4) ^ 2 := by positivity
  have hd1 : 0 < (g + c / 4) ^ 2 := by positivity
  apply (div_le_div_iff₀ hd hd1).mpr
  have hpos : 0 ≤ (1 - t) * c *
      ((1 + t) * (c * g ^ 2 - a ^ 2 * (g / 2 + c / 16)) +
        t * (a ^ 2 + c ^ 2) * g / 2) := by
    apply mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hc)
    apply add_nonneg
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr hgap)
    · positivity
  nlinarith

/-- The elementary parameter bounds imply the endpoint variance condition. -/
theorem variance_endpoint_gap (a c g : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1/5)
    (hac : a ≤ c) (hc1 : c ≤ 1) (hg0 : 3/4 ≤ g) (hg1 : g ≤ 1) :
    a ^ 2 * (g / 2 + c / 16) ≤ c * g ^ 2 := by
  have hc : 0 ≤ c := ha.trans hac
  have ha2 : a ^ 2 ≤ c / 5 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  have hg2 : 9/16 ≤ g ^ 2 := by nlinarith
  have hsum : g / 2 + c / 16 ≤ 9/16 := by linarith
  have hprod1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg a)
  have hprod2 := mul_le_mul_of_nonneg_left hg2 hc
  nlinarith

end PoissonReserve.R019
