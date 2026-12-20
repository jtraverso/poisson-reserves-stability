module

public import PoissonReserve.RescueGatePathComparison
public import PoissonReserve.RescueAllScalar


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

/-- A proved linear gate comparison and a normalized base coefficient bound
combine into the exact squared intensity used by the scalar certificates. -/
theorem gate_comparison_squared (J J₀ K V α p₀ μ W C : ℝ) (j : ℕ)
    (hJ : 0≤J) (hK : 0≤K) (hV : 0≤V) (hα : 0≤α)
    (hmean : α*p₀=μ)
    (hcomparison : J≤K*(Real.sqrt V*α)^j*J₀)
    (hbase : (j.factorial : ℝ)*J₀≤(p₀*W)^j*C) :
    (J*(j.factorial : ℝ))^2 ≤ K^2*(V*(μ*W)^2)^j*C^2 := by
  have hfact : (0 : ℝ)≤j.factorial := Nat.cast_nonneg _
  have hscale : 0≤K*(Real.sqrt V*α)^j := by positivity
  have hlin : J*(j.factorial : ℝ)≤K*(Real.sqrt V*(μ*W))^j*C := by
    calc
      _ ≤ (K*(Real.sqrt V*α)^j*J₀)*(j.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hcomparison hfact
      _ = (K*(Real.sqrt V*α)^j)*((j.factorial : ℝ)*J₀) := by ring
      _ ≤ (K*(Real.sqrt V*α)^j)*((p₀*W)^j*C) := mul_le_mul_of_nonneg_left hbase hscale
      _ = K*(Real.sqrt V*(μ*W))^j*C := by
        have heq : (Real.sqrt V*α)*(p₀*W)=Real.sqrt V*(μ*W) := by rw [←hmean]; ring
        rw [show (K*(Real.sqrt V*α)^j)*((p₀*W)^j*C)=
          K*((Real.sqrt V*α)^j*(p₀*W)^j)*C by ring, ←mul_pow,heq]
  have hsq := pow_le_pow_left₀ (mul_nonneg hJ hfact) hlin 2
  convert hsq using 1
  symm
  conv_lhs => rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm j 2,pow_mul,mul_pow,Real.sq_sqrt hV]

theorem normalized_rescue_cost_identity (K V μ p W C : ℝ) (j : ℕ) (hp : p≠0) :
    K^2*(V*(μ*W)^2)^j*C^2 =
      (p*W)^(2*j)*(K^2*(V*(μ/p)^2)^j)*C^2 := by
  have heq : (p*W)^2*(V*(μ/p)^2)=V*(μ*W)^2 := by field_simp
  rw [pow_mul,show ((p*W)^2)^j*(K^2*(V*(μ/p)^2)^j)*C^2=
    K^2*(((p*W)^2)^j*(V*(μ/p)^2)^j)*C^2 by ring, ←mul_pow,heq]

/-- The refined comparison is converted to its exact normalized cost. -/
theorem rescue_refined_squared_comparison (d : ℝ) (j : ℕ) (t J J₀ W C : ℝ)
    (hd : 5≤d) (hj : 2≤j) (ht : 0≤t) (hphys : 2*(j:ℝ)≤d+1) (hJ : 0≤J)
    (hcomparison : J≤rescueBankInflation d (repairSurvival d j) t j *
      (Real.sqrt (rescueRefinedVariance d j t)*rescueRefinedAlpha d j t)^j*J₀)
    (hbase : (j.factorial : ℝ)*J₀≤((((3+rescueRefinedTime d j t)/18)*W)^j)*C) :
    (J*(j.factorial : ℝ))^2≤(rescuePathMarginal d t*W)^(2*j)*
      (rescueRefinedCost d j t*C^2) := by
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hq := repairSurvival_bounds d j hd hjR
  have hg := repairGateMean_bounds d j hd hjR
  have hc := rescueRefinedTrigger_bounds d j hd hjR
  have hc0 : 0≤rescueRefinedTrigger d j := (by positivity : 0≤1/d).trans hc.1
  have hα : 0≤rescueRefinedAlpha d j t := by
    unfold rescueRefinedAlpha
    nlinarith [mul_nonneg ht hc0]
  have hK := rescueBankInflation_nonneg d (repairSurvival d j) t j (by linarith) (by linarith) ht hphys
  have hV : 0≤rescueRefinedVariance d j t := by unfold rescueRefinedVariance; positivity
  have hsq := gate_comparison_squared J J₀ _ _ _ _ _ W C j hJ hK hV hα
    (rescue_refined_row_intensity d j t hd hjR ht) hcomparison hbase
  rw [normalized_rescue_cost_identity _ _ _ (rescuePathMarginal d t) W C j
    (ne_of_gt (rescuePathMarginal_pos d t hd ht))] at hsq
  simpa only [rescueRefinedCost,mul_assoc] using hsq

/-- The coarse comparison is converted to its exact normalized cost. -/
theorem rescue_coarse_squared_comparison (d : ℝ) (j : ℕ) (t J J₀ W C : ℝ)
    (hd : 5≤d) (hj : 2≤j) (ht : 0≤t) (hphys : 2*(j:ℝ)≤d+1) (hJ : 0≤J)
    (hcomparison : J≤(Real.sqrt (rescueCoarseVariance d j (rescueCoarseTrigger d j) t)*
      rescueCoarseAlpha d j t)^j*J₀)
    (hbase : (j.factorial : ℝ)*J₀≤((((3+rescueCoarseTime d j t)/18)*W)^j)*C) :
    (J*(j.factorial : ℝ))^2≤(rescuePathMarginal d t*W)^(2*j)*
      (rescueCoarseCost d j t*C^2) := by
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hg := repairGateMean_bounds d j hd hjR
  have hc := rescueRefinedTrigger_bounds d j hd hjR
  have hcc := rescueCoarseTrigger_lower d j hd hjR hphys
  have hc0 : 0≤rescueCoarseTrigger d j := (by positivity : 0≤1/d).trans (hc.1.trans hcc)
  have hα : 0≤rescueCoarseAlpha d j t := by
    unfold rescueCoarseAlpha
    nlinarith [mul_nonneg ht hc0]
  have hV : 0≤rescueCoarseVariance d j (rescueCoarseTrigger d j) t := by unfold rescueCoarseVariance; positivity
  have hsq := gate_comparison_squared J J₀ 1 _ _ _ _ W C j hJ (by norm_num) hV hα
    (rescue_coarse_row_intensity d j t hd hjR hphys ht) (by simpa using hcomparison) hbase
  rw [normalized_rescue_cost_identity _ _ _ (rescuePathMarginal d t) W C j
    (ne_of_gt (rescuePathMarginal_pos d t hd ht))] at hsq
  simpa only [rescueCoarseCost,one_pow,one_mul,mul_assoc] using hsq

end PoissonReserve.R019
