module

public import PoissonReserve.RescueAllScalar
public import PoissonReserve.RepairAllScalar


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

/-- Compose the proved inclusion comparator with the unrepaired coefficient bound. -/
theorem coefficient_comparator_compose (J V K A p W D : ℝ) (j : ℕ)
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hcomp : J ≤ K*A^j*V)
    (hV : V ≤ (p*W)^j/(j.factorial : ℝ)*D) :
    J ≤ K*(A*p*W)^j/(j.factorial : ℝ)*D := by
  have h := hcomp.trans (mul_le_mul_of_nonneg_left hV (mul_nonneg hK (pow_nonneg hA j)))
  convert h using 1
  simp only [mul_pow]
  ring

/-- No activity total is divided out, so zero activities are included. -/
theorem coefficient_comparator_squared_normalized (J K H b p W D : ℝ) (j : ℕ)
    (hJ : 0 ≤ J) (hp : 0 < p)
    (hcomp : J ≤ K*(H*b*W)^j/(j.factorial : ℝ)*D) :
    (J*(j.factorial : ℝ))^2 ≤ (p*W)^(2*j) *
      (K^2*(H^2*(b/p)^2)^j*D^2) := by
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hlin : J*(j.factorial : ℝ) ≤ K*(H*b*W)^j*D := by
    have hm := mul_le_mul_of_nonneg_right hcomp hf.le
    convert hm using 1
    field_simp
  have hsq := pow_le_pow_left₀ (mul_nonneg hJ hf.le) hlin 2
  have heq : (K*(H*b*W)^j*D)^2 = (p*W)^(2*j) * (K^2*(H^2*(b/p)^2)^j*D^2) := by
    simp only [mul_pow, div_pow, ← pow_mul]
    field_simp
    simp only [Nat.mul_comm]
    ring
  rw [← heq]
  exact hsq

/-- Repair's final profile follows from its verified scalar budget and its comparator. -/
theorem repair_coefficient_profile_of_comparison (s d j : ℕ) (t J W : ℝ)
    (h : RescuePhysicalScalarDomain s d j) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hW : 0 ≤ W)
    (hcomparison : (J * (j.factorial : ℝ)) ^ 2 ≤
      (R016.redirectionMarginal d t * W) ^ (2 * j) *
        (repairNormalizedCost d j t * degreeProfile (repairBaseProfile s d) j ^ 2)) :
    J ≤ ((R016.redirectionMarginal d t * W) ^ j / (j.factorial : ℝ)) *
      degreeProfile (1 / (400 * (s : ℝ))) j := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by have := h.1; omega)
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast h.2.1
  have hjs : (j : ℝ) ≤ 2 * s := by exact_mod_cast h.2.2.2.2.2.1
  have hp := repairMarginal_pos d t hd ht
  have hC : 0 ≤ degreeProfile (1 / (400 * (s : ℝ))) j := by
    apply degreeProfile_nonneg _ _ (by positivity)
    rw [mul_one_div]
    apply (div_le_one (by positivity)).mpr
    nlinarith
  have hspend := repair_all_scalar_spending s d j t h ht ht1
  have hsq := hcomparison.trans
    (mul_le_mul_of_nonneg_left hspend (pow_nonneg (mul_nonneg hp.le hW) (2 * j)))
  have hr : 0 ≤ (R016.redirectionMarginal d t * W) ^ j * degreeProfile (1 / (400 * (s : ℝ))) j :=
    mul_nonneg (pow_nonneg (mul_nonneg hp.le hW) j) hC
  have hsq' : (J * (j.factorial : ℝ)) ^ 2 ≤
      ((R016.redirectionMarginal d t * W) ^ j * degreeProfile (1 / (400 * (s : ℝ))) j) ^ 2 := by
    simpa [mul_pow, ← pow_mul, Nat.mul_comm] using hsq
  have hlin : J * (j.factorial : ℝ) ≤
      (R016.redirectionMarginal d t * W) ^ j * degreeProfile (1 / (400 * (s : ℝ))) j := by nlinarith
  have hfact : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hdiv := (le_div_iff₀ hfact).mpr hlin
  convert hdiv using 1
  ring

end PoissonReserve.R019
