module

public import PoissonReserve.RescueCoefficientAlgebra
public import PoissonReserve.RescueSelectedBaseProfiles


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- The two linear coefficient comparisons, with every base-profile and scalar
obligation discharged, imply the claimed 1/(400s) rescue profile. -/
theorem rescue_profile_from_linear_comparisons (net : PhysicalIncidence E B R)
    (d j : ℕ) (t J : ℝ) (b : E→ℝ) (hb : ∀e,0≤b e)
    (h : RescuePhysicalScalarDomain (Fintype.card B) d j)
    (ht : 0≤t) (ht1 : t≤1) (hJ : 0≤J)
    (hrefined : RescueFiniteDomain (Fintype.card B) d j →
      J≤rescueBankInflation d (repairSurvival d j) t j *
        (Real.sqrt (rescueRefinedVariance d j t)*rescueRefinedAlpha d j t)^j *
        (generatingPolynomial (physicalWeight net (rescueRefinedTime d j t))
          (physicalOutput net) b).coeff j)
    (hcoarse : ¬RescueFiniteDomain (Fintype.card B) d j →
      J≤(Real.sqrt (rescueCoarseVariance d j (rescueCoarseTrigger d j) t)*rescueCoarseAlpha d j t)^j *
        (generatingPolynomial (physicalWeight net (rescueCoarseTime d j t))
          (physicalOutput net) b).coeff j) :
    J≤((rescuePathMarginal d t*(∑e,b e))^j/(j.factorial : ℝ))*
      degreeProfile (1/(400*(Fintype.card B : ℝ))) j := by
  have hs := h.1
  have hd := h.2.1
  have hj := h.2.2.2.2.1
  have hjs := h.2.2.2.2.2.1
  have hjd := h.2.2.2.2.2.2
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hphys : 2*(j:ℝ)≤d+1 := by exact_mod_cast (show 2*j≤d+1 by omega)
  apply rescue_coefficient_profile_of_comparison (Fintype.card B) d j t J (∑e,b e)
    h ht ht1 (Finset.sum_nonneg (fun e _ => hb e))
  by_cases hfinite : RescueFiniteDomain (Fintype.card B) d j
  · have hu := rescue_refined_time_interval d j t hdR hjR ht ht1
    have hbase := rescue_finite_selected_profile net d j (rescueRefinedTime d j t)
      hfinite hu.1 (rescue_refined_time_le_finite d j t hd hj ht ht1) b hb
    have hsq := rescue_refined_squared_comparison d j t J
      ((generatingPolynomial (physicalWeight net (rescueRefinedTime d j t)) (physicalOutput net) b).coeff j)
      (∑e,b e) (rescueFiniteCoefficient (Fintype.card B) d j) hdR hj ht hphys hJ (hrefined hfinite) hbase
    simpa only [rescueSelectedCost,ite_eq_left hfinite] using hsq
  · have hu := rescue_coarse_time_interval d j t hdR hjR hphys ht ht1
    have hbase := physical_profile_48 net (rescueCoarseTime d j t) hu.1 hu.2 hs b hb j hjs
    have hsq := rescue_coarse_squared_comparison d j t J
      ((generatingPolynomial (physicalWeight net (rescueCoarseTime d j t)) (physicalOutput net) b).coeff j)
      (∑e,b e) (degreeProfile (1/(48*(Fintype.card B : ℝ))) j) hdR hj ht hphys hJ (hcoarse hfinite) hbase
    simpa only [rescueSelectedCost,ite_eq_right hfinite] using hsq

end PoissonReserve.R019
