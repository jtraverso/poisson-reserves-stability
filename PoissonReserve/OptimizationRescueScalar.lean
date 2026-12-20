module

public import PoissonReserve.OptimizationRescueFiniteReal
public import PoissonReserve.OptimizationRescueBudget
public import PoissonReserve.AdaptiveRescueScalar


@[expose] public section

noncomputable section
namespace PoissonReserve.R020
open R019

/-- Uniform optimized spending, for all physical triples and every real time. -/
theorem rescue_optimized_all_scalar_spending (s d j : ℕ) (t : ℝ)
    (h : RescuePhysicalScalarDomain s d j) (ht : 0≤t) (ht1 : t≤1) :
    rescueSelectedCost s d j t≤degreeProfile (1/(91*(s : ℝ))) j ^ 2 := by
  have hs:=h.1
  have hd:=h.2.1
  have hphysical:=h.2.2.1
  have hj:=h.2.2.2.2.1
  have hjs:=h.2.2.2.2.2.1
  have hjd:=h.2.2.2.2.2.2
  have hs0 : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hjsR : (j:ℝ)≤2*s := by exact_mod_cast hjs
  have hphys : 2*(j:ℝ)≤d+1 := by exact_mod_cast (show 2*j≤d+1 by omega)
  unfold rescueSelectedCost
  split_ifs with hf
  · exact rescue_optimized_refined_spending s d j t hf ht ht1
  · by_cases hb : RescueOptimizedBridgeDomain s d j
    · exact rescue_optimized_bridge_spending s d j t hb ht ht1
    · have hB : rescueCoarseBudget d≤43/(8736*(s : ℝ)) := by
        by_cases hs27 : 27≤s
        · apply rescue_optimized_budget_general
          · exact_mod_cast hs27
          · have hh : (7:ℝ)*s≤2*d+2 := by exact_mod_cast hphysical
            linarith
        · have hs26 : s≤26 := by omega
          have hdcut : rescueOptimizedCutoff s≤d := by
            by_contra hn
            exact hb ⟨h,hs26,by omega,hf⟩
          exact rescue_optimized_budget_above_cutoff s d hs hs26 hdcut
      have hbudget : 2*rescueCoarseBudget d≤1/(48*(s : ℝ))-1/(91*(s : ℝ)) := by
        rw [←rescue_optimized_threshold (s : ℝ) (ne_of_gt hs0)]
        linarith
      apply rescue_coarse_path_spending_parametric d (1/(48*(s : ℝ))) (1/(91*(s : ℝ))) j t
        hdR hj hphys ht ht1 (by positivity)
      · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      · rw [mul_one_div]
        exact (div_le_one (by positivity)).mpr (by nlinarith)
      · exact hbudget

end PoissonReserve.R020
