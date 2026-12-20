module

public import PoissonReserve.BinomialParameterMonotonicity


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def rescueBankInflation (d q t : ℝ) (j : ℕ) : ℝ :=
  (∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * q ^ (j - r) * t ^ r /
    bankDenominator d r) / (q + t / d) ^ j

def rescueBankRho (d : ℝ) (r : ℕ) : ℝ := d ^ r / bankDenominator d r

theorem bankDenominator_physical_pos (d : ℝ) (j r : ℕ)
    (_hd : 0 < d) (hphys : 2 * (j : ℝ) ≤ d + 1) (hr : r ≤ j) :
    0 < bankDenominator d r := by
  unfold bankDenominator
  apply Finset.prod_pos
  intro u hu
  have hur : u < r := Finset.mem_range.mp hu
  have huj : (u : ℝ) + 1 ≤ j := by exact_mod_cast (show u + 1 ≤ j by omega)
  linarith

theorem rescueBankRho_mono (d : ℝ) (j r : ℕ)
    (hd : 0 < d) (hphys : 2 * (j : ℝ) ≤ d + 1) (hr : r < j) :
    rescueBankRho d r ≤ rescueBankRho d (r + 1) := by
  have hden := bankDenominator_physical_pos d j r hd hphys hr.le
  have hrj : (r : ℝ) + 1 ≤ j := by exact_mod_cast hr
  have hlast : 0 < d - 2 * r := by linarith
  unfold rescueBankRho
  have hrec : bankDenominator d (r + 1) = bankDenominator d r * (d - 2 * r) :=
    Finset.prod_range_succ _ _
  rw [hrec, pow_succ]
  apply (div_le_div_iff₀ hden (mul_pos hden hlast)).mpr
  have hnonneg := mul_nonneg (mul_nonneg (pow_nonneg hd.le r) hden.le)
    (Nat.cast_nonneg (α := ℝ) r)
  nlinarith

theorem rescueBankInflation_binomial (d q t : ℝ) (j : ℕ)
    (hd : 0 < d) (hq : 0 < q) (ht : 0 ≤ t) :
    rescueBankInflation d q t j =
      binomialTransform (rescueBankRho d) (t / (d * q + t)) j 0 := by
  have hsum : 0 < t / d + q := by positivity
  have hp : t / (d * q + t) = (t / d) / (t / d + q) := by
    have hd0 := ne_of_gt hd
    have hdq : d * q + t ≠ 0 := ne_of_gt (by positivity)
    field_simp
    ring
  rw [hp, binomialTransform_sum]
  unfold rescueBankInflation
  apply (div_eq_iff (ne_of_gt (pow_pos (by linarith : 0 < q + t / d) j))).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  have hrj : r ≤ j := by simpa using Finset.mem_range.mp hr
  have hs := binomialWeight_scale (t / d) q j r (ne_of_gt hsum) hrj
  simp only [Nat.zero_add]
  calc
    (j.choose r : ℝ) * q ^ (j - r) * t ^ r / bankDenominator d r =
        ((j.choose r : ℝ) * (t / d) ^ r * q ^ (j - r)) * rescueBankRho d r := by
      unfold rescueBankRho
      rw [div_pow]
      have hd0 : d ≠ 0 := ne_of_gt hd
      field_simp
    _ = ((t / d + q) ^ j * binomialWeight ((t / d) / (t / d + q)) j r) * rescueBankRho d r := by rw [hs]
    _ = _ := by rw [add_comm (t / d) q]; ring

theorem rescueBankInflation_endpoint (d q t : ℝ) (j : ℕ)
    (hd : 0 < d) (hq : 0 < q) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hphys : 2 * (j : ℝ) ≤ d + 1) :
    rescueBankInflation d q t j ≤ rescueBankInflation d q 1 j := by
  rw [rescueBankInflation_binomial d q t j hd hq ht,
    rescueBankInflation_binomial d q 1 j hd hq (by norm_num)]
  have hden : 0 < d * q + t := by positivity
  have hden1 : 0 < d * q + 1 := by positivity
  apply binomialTransform_mono_parameter_bounded _ _ _ j j 0 (by positivity)
  · apply (div_le_div_iff₀ hden hden1).mpr
    nlinarith [mul_nonneg (mul_nonneg hd.le hq.le) (sub_nonneg.mpr ht1)]
  · exact (div_le_one hden1).mpr (by nlinarith [mul_pos hd hq])
  · intro r hr
    exact rescueBankRho_mono d j r hd hphys hr
  · omega

end PoissonReserve.R019
