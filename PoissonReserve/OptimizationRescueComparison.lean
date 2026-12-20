module

public import PoissonReserve.OptimizationRescueScalar
public import PoissonReserve.RescueProfileFromMajorants


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R020
open R019

theorem rescue_optimized_coefficient_profile_of_comparison (s d j : ℕ) (t J W : ℝ)
    (h : RescuePhysicalScalarDomain s d j) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hW : 0 ≤ W)
    (hcomparison : (J * (j.factorial : ℝ)) ^ 2 ≤
      (rescuePathMarginal d t * W) ^ (2 * j) * rescueSelectedCost s d j t) :
    J ≤ ((rescuePathMarginal d t * W) ^ j / (j.factorial : ℝ)) *
      degreeProfile (1 / (91 * (s : ℝ))) j := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by have := h.1; omega)
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast h.2.1
  have hjs : (j : ℝ) ≤ 2 * s := by exact_mod_cast h.2.2.2.2.2.1
  have hp := rescuePathMarginal_pos d t hd ht
  have hC : 0 ≤ degreeProfile (1 / (91 * (s : ℝ))) j := by
    apply degreeProfile_nonneg _ _ (by positivity)
    rw [mul_one_div]
    apply (div_le_one (by positivity)).mpr
    nlinarith
  have hspend := rescue_optimized_all_scalar_spending s d j t h ht ht1
  have hsq := hcomparison.trans
    (mul_le_mul_of_nonneg_left hspend (pow_nonneg (mul_nonneg hp.le hW) (2 * j)))
  have hr : 0 ≤ (rescuePathMarginal d t * W) ^ j * degreeProfile (1 / (91 * (s : ℝ))) j := by
    exact mul_nonneg (pow_nonneg (mul_nonneg hp.le hW) j) hC
  have hsq' : (J * (j.factorial : ℝ)) ^ 2 ≤
      ((rescuePathMarginal d t * W) ^ j * degreeProfile (1 / (91 * (s : ℝ))) j) ^ 2 := by
    simpa [mul_pow, ← pow_mul, Nat.mul_comm] using hsq
  have hlin : J * (j.factorial : ℝ) ≤
      (rescuePathMarginal d t * W) ^ j * degreeProfile (1 / (91 * (s : ℝ))) j := by nlinarith
  have hfact : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hdiv := (le_div_iff₀ hfact).mpr hlin
  convert hdiv using 1
  ring


variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

theorem rescue_optimized_profile_from_linear_comparisons (net : PhysicalIncidence E B R)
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
      degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
  have hs := h.1
  have hd := h.2.1
  have hj := h.2.2.2.2.1
  have hjs := h.2.2.2.2.2.1
  have hjd := h.2.2.2.2.2.2
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hphys : 2*(j:ℝ)≤d+1 := by exact_mod_cast (show 2*j≤d+1 by omega)
  apply rescue_optimized_coefficient_profile_of_comparison (Fintype.card B) d j t J (∑e,b e)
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


variable {Ω : Type*} [Fintype Ω]

theorem rescue_optimized_profile_from_gate_majorants (net : PhysicalIncidence E B R)
    (μ : Ω→ℝ) (M : Ω→Finset E) (hμ : ∀ω,0≤μ ω)
    (hM : lawCompatible (physicalCompatible net) μ M)
    (d j : ℕ) (t : ℝ) (b : E→ℝ) (hb : ∀e,0≤b e)
    (h : RescuePhysicalScalarDomain (Fintype.card B) d j) (ht : 0≤t) (ht1 : t≤1)
    (hrefined : RescueFiniteDomain (Fintype.card B) d j →
      ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S), S.card=j →
        inclusionMass μ M S≤rescueBankInflation d (repairSurvival d j) t j *
          rescueGateAverage (restrictIncidence net S hS) (repairSurvival d j) (repairHazard d j)
            (t*rescueRefinedTrigger d j) (rescuePrivateClock d t))
    (hcoarse : ¬RescueFiniteDomain (Fintype.card B) d j →
      ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S), S.card=j →
        inclusionMass μ M S≤
          rescueGateAverage (restrictIncidence net S hS) (repairSurvival d j) (repairHazard d j)
            (t*rescueCoarseTrigger d j) (rescuePrivateClock d t)) :
    (generatingPolynomial μ M b).coeff j≤
      ((rescuePathMarginal d t*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
  have hdR : (5:ℝ)≤d := by exact_mod_cast h.2.1
  have hj := h.2.2.2.2.1
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hjs := h.2.2.2.2.2.1
  have hjd := h.2.2.2.2.2.2
  have hphys : 2*(j:ℝ)≤d+1 := by exact_mod_cast (show 2*j≤d+1 by omega)
  have hJ : 0≤(generatingPolynomial μ M b).coeff j := by
    rw [generatingPolynomial_coeff]
    exact homogeneousMoment_nonneg μ M hμ j b hb
  apply rescue_optimized_profile_from_linear_comparisons net d j t _ b hb h ht ht1 hJ
  · intro hfinite
    apply generatingCoefficient_compare_on_compatible (physicalCompatible net) μ M
      (physicalWeight net (rescueRefinedTime d j t)) (physicalOutput net) hM
      (physical_lawCompatible net _) b hb j
      (rescueBankInflation d (repairSurvival d j) t j *
        (Real.sqrt (rescueRefinedVariance d j t)*rescueRefinedAlpha d j t)^j)
    intro S hS hcard
    have hg := rescue_gate_refined_path (restrictIncidence net S hS) d j t hdR hjR ht ht1
    have hg' : rescueGateAverage (restrictIncidence net S hS) (repairSurvival d j) (repairHazard d j)
        (t*rescueRefinedTrigger d j) (rescuePrivateClock d t) ≤
        (Real.sqrt (rescueRefinedVariance d j t)*rescueRefinedAlpha d j t)^j *
          inclusionMass (physicalWeight net (rescueRefinedTime d j t)) (physicalOutput net) S := by
      simpa only [Fintype.card_coe,hcard,physicalInclusion_restrict_univ] using hg
    have hq := repairSurvival_bounds d j hdR hjR
    have hK := rescueBankInflation_nonneg d (repairSurvival d j) t j (by linarith) (by linarith) ht hphys
    have hh := (hrefined hfinite S hS hcard).trans (mul_le_mul_of_nonneg_left hg' hK)
    simpa only [mul_assoc] using hh
  · intro hfinite
    apply generatingCoefficient_compare_on_compatible (physicalCompatible net) μ M
      (physicalWeight net (rescueCoarseTime d j t)) (physicalOutput net) hM
      (physical_lawCompatible net _) b hb j
      ((Real.sqrt (rescueCoarseVariance d j (rescueCoarseTrigger d j) t)*rescueCoarseAlpha d j t)^j)
    intro S hS hcard
    have hg := rescue_gate_coarse_path (restrictIncidence net S hS) d j t hdR hjR hphys ht ht1
    have hg' : rescueGateAverage (restrictIncidence net S hS) (repairSurvival d j) (repairHazard d j)
        (t*rescueCoarseTrigger d j) (rescuePrivateClock d t) ≤
        (Real.sqrt (rescueCoarseVariance d j (rescueCoarseTrigger d j) t)*rescueCoarseAlpha d j t)^j *
          inclusionMass (physicalWeight net (rescueCoarseTime d j t)) (physicalOutput net) S := by
      simpa only [Fintype.card_coe,hcard,physicalInclusion_restrict_univ] using hg
    exact (hcoarse hfinite S hS hcard).trans hg'


end PoissonReserve.R020
