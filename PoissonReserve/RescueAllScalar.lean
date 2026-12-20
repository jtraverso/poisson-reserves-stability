module

public import PoissonReserve.RescueScalarSpending


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

def RescuePhysicalScalarDomain (s d j : ℕ) : Prop :=
  1 ≤ s ∧ 5 ≤ d ∧ 7 * s ≤ 2 * d + 2 ∧ d % 2 = 1 ∧
  2 ≤ j ∧ j ≤ 2 * s ∧ j + 2 * s ≤ d + 1

instance (s d j : ℕ) : Decidable (RescuePhysicalScalarDomain s d j) := by
  unfold RescuePhysicalScalarDomain
  infer_instance

def rescueSelectedCost (s d j : ℕ) (t : ℝ) : ℝ :=
  if RescueFiniteDomain s d j then
    rescueRefinedCost d j t * (rescueFiniteCoefficient s d j : ℝ) ^ 2
  else rescueCoarseCost d j t * degreeProfile (1 / (48 * (s : ℝ))) j ^ 2

/-- All physical parameter triples and all real interpolation times are covered. -/
theorem rescue_all_scalar_spending (s d j : ℕ) (t : ℝ)
    (h : RescuePhysicalScalarDomain s d j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    rescueSelectedCost s d j t ≤ degreeProfile (1 / (400 * (s : ℝ))) j ^ 2 := by
  obtain ⟨hs, hd, hphysical, hodd, hj, hjs, hjd⟩ := h
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hjsR : (j : ℝ) ≤ 2 * s := by exact_mod_cast hjs
  have hphysR : 2 * (j : ℝ) ≤ d + 1 := by exact_mod_cast (show 2 * j ≤ d + 1 by omega)
  unfold rescueSelectedCost
  split_ifs with hfinite
  · exact rescue_finite_path_spending s d j t hfinite ht ht1
  · have hB : rescueCoarseBudget d ≤ 11 / (1200 * (s : ℝ)) := by
      by_cases hs15 : 15 ≤ s
      · apply rescueCoarseBudget_general
        · exact_mod_cast hs15
        · have hh : (7 : ℝ) * s ≤ 2 * d + 2 := by exact_mod_cast hphysical
          linarith
      · have hs14 : s ≤ 14 := by omega
        have hdcut : rescueFiniteCutoff s ≤ d := by
          by_contra hn
          apply hfinite
          exact ⟨hs, hs14, hd, hphysical, hodd, by omega, hj, hjs, hjd⟩
        exact rescueCoarseBudget_above_cutoff s d hs hs14 hdcut
    exact rescue_infinite_path_spending s d j t hs0 hdR hj hjsR hphysR ht ht1 hB

/-- Conversion from the two proved coefficient comparators is scalar and root-free. -/
theorem rescue_coefficient_profile_of_comparison (s d j : ℕ) (t J W : ℝ)
    (h : RescuePhysicalScalarDomain s d j) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hW : 0 ≤ W)
    (hcomparison : (J * (j.factorial : ℝ)) ^ 2 ≤
      (rescuePathMarginal d t * W) ^ (2 * j) * rescueSelectedCost s d j t) :
    J ≤ ((rescuePathMarginal d t * W) ^ j / (j.factorial : ℝ)) *
      degreeProfile (1 / (400 * (s : ℝ))) j := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by have := h.1; omega)
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast h.2.1
  have hjs : (j : ℝ) ≤ 2 * s := by exact_mod_cast h.2.2.2.2.2.1
  have hp := rescuePathMarginal_pos d t hd ht
  have hC : 0 ≤ degreeProfile (1 / (400 * (s : ℝ))) j := by
    apply degreeProfile_nonneg _ _ (by positivity)
    rw [mul_one_div]
    apply (div_le_one (by positivity)).mpr
    nlinarith
  have hspend := rescue_all_scalar_spending s d j t h ht ht1
  have hsq := hcomparison.trans
    (mul_le_mul_of_nonneg_left hspend (pow_nonneg (mul_nonneg hp.le hW) (2 * j)))
  have hr : 0 ≤ (rescuePathMarginal d t * W) ^ j * degreeProfile (1 / (400 * (s : ℝ))) j := by
    exact mul_nonneg (pow_nonneg (mul_nonneg hp.le hW) j) hC
  have hsq' : (J * (j.factorial : ℝ)) ^ 2 ≤
      ((rescuePathMarginal d t * W) ^ j * degreeProfile (1 / (400 * (s : ℝ))) j) ^ 2 := by
    simpa [mul_pow, ← pow_mul, Nat.mul_comm] using hsq
  have hlin : J * (j.factorial : ℝ) ≤
      (rescuePathMarginal d t * W) ^ j * degreeProfile (1 / (400 * (s : ℝ))) j := by nlinarith
  have hfact : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hdiv := (le_div_iff₀ hfact).mpr hlin
  convert hdiv using 1
  ring

end PoissonReserve.R019
