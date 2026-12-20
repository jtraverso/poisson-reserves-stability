module

public import PoissonReserve.RepairScalarRegions
public import PoissonReserve.RepairTimeBounds


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem repairBaseProfile_physical_bounds (s d j : ℕ) (hs : 1 ≤ s) (hjs : j ≤ 2*s) :
    0 ≤ 1/(400*(s : ℝ)) ∧ 1/(400*(s : ℝ)) ≤ repairBaseProfile s d ∧
    (j : ℝ) * repairBaseProfile s d ≤ 1 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hjr : (j : ℝ) ≤ 2*s := by exact_mod_cast hjs
  refine ⟨by positivity, ?_⟩
  unfold repairBaseProfile
  split_ifs with hs1 hs2
  · subst s
    norm_num at hjr ⊢
    have hjR : (j : ℝ) ≤ 2 := by exact_mod_cast hjr
    linarith
  · obtain ⟨rfl, hd⟩ := hs2
    norm_num at hjr ⊢
    have hjR : (j : ℝ) ≤ 4 := by exact_mod_cast hjr
    linarith
  · constructor
    · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · rw [mul_one_div]
      exact (div_le_one (by positivity)).mpr (by nlinarith)

theorem repair_intensity_pos (d j h : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) (hh : 0 ≤ h) :
    0 < repairIntensitySquare d j h := by
  have heta := (repair_eta_bounds d j hd hj).1
  unfold repairIntensitySquare repairSecondGate repairComparatorMean
  positivity

theorem repair_endpoint_scalar_spending (s d j : ℕ) (h : RescuePhysicalScalarDomain s d j) :
    repairNormalizedCost d j 1 * degreeProfile (repairBaseProfile s d) j ^ 2 ≤
      degreeProfile (1/(400*(s : ℝ))) j ^ 2 := by
  have hs := h.1
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast h.2.1
  have hj := h.2.2.2.2.1
  have hjs := h.2.2.2.2.2.1
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hI := repair_intensity_pos d j 1 hd hjr (by norm_num)
  have hp : 0 < R016.endpointMarginal d := by have := R016.endpoint_uniform_lower d hd; linarith
  have hbounds := repairBaseProfile_physical_bounds s d j hs hjs
  have hspend : repairIntensitySquare d j 1 ^ j * degreeProfile (repairBaseProfile s d) j ^ 2 ≤
      R016.endpointMarginal d ^ (2*j) * degreeProfile (1/(400*(s : ℝ))) j ^ 2 := by
    by_cases hs1 : s = 1
    · subst s
      have hj2 : j = 2 := by omega
      subst j
      have hratio := repair_ratio_s1 d hd
      have hlin : repairIntensitySquare d 2 1 * (3/4) ≤ R016.endpointMarginal d ^ 2 * (399/400) := by
        have hb := (le_div_iff₀ hI).mp hratio
        nlinarith
      have hsq := pow_le_pow_left₀ (mul_nonneg hI.le (by norm_num : (0 : ℝ) ≤ 3/4)) hlin 2
      norm_num [repairBaseProfile, degreeProfile, Finset.prod_range_succ, mul_pow, ← pow_mul] at hsq ⊢
      exact hsq
    · have hs2 : 2 ≤ s := by omega
      have hb := repair_ratio_physical s d j h hs2
      have ht := profile_squared_scale_transfer (repairBaseProfile s d) (1/(400*(s : ℝ)))
        (R016.endpointMarginal d ^ 2) (repairIntensitySquare d j 1) j hj
        hbounds.1 hbounds.2.1 hbounds.2.2 hI hb
      simpa [← pow_mul] using ht
  have hnum : 1 ^ 2 * (repairSecondGate d j * repairComparatorMean d j 1 ^ 2) ^ j *
      degreeProfile (repairBaseProfile s d) j ^ 2 ≤
      R016.endpointMarginal d ^ (2*j) * degreeProfile (1/(400*(s : ℝ))) j ^ 2 := by
    simpa [repairIntensitySquare] using hspend
  have hn := normalized_power_spending _ _ _ _ _ _ j hp hnum
  rw [← R016.endpoint_identity d (by linarith) (by linarith)] at hn
  simpa [repairNormalizedCost] using hn

theorem repair_all_scalar_spending (s d j : ℕ) (t : ℝ)
    (h : RescuePhysicalScalarDomain s d j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    repairNormalizedCost d j t * degreeProfile (repairBaseProfile s d) j ^ 2 ≤
      degreeProfile (1/(400*(s : ℝ))) j ^ 2 := by
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast h.2.1
  have hj := h.2.2.2.2.1
  exact (mul_le_mul_of_nonneg_right (repair_cost_endpoint d j t hd hj ht ht1)
    (sq_nonneg _)).trans (repair_endpoint_scalar_spending s d j h)

end PoissonReserve.R019
