module

public import PoissonReserve.RescueProfileFromComparisons
public import PoissonReserve.InclusionCoefficientComparison


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R Ω : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype Ω]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

omit [Fintype Ω] in
theorem physicalInclusion_restrict_univ (net : PhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net) S) (u : ℝ) :
    redirectionInclusion (restrictIncidence net S hS) u Finset.univ =
      inclusionMass (physicalWeight net u) (physicalOutput net) S := by
  rw [←physicalRestriction_inclusion,←physicalInclusion_image]
  have himage : (Finset.univ : Finset S).image Subtype.val=S := by ext e; simp
  rw [himage]
  rfl

/-- All remaining analytic steps are discharged from explicit inclusion
majorants by the finite bank/gate expression. The hypotheses are the two
bank-comparison statements for compatible physical sets. -/
theorem rescue_profile_from_gate_majorants (net : PhysicalIncidence E B R)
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
        degreeProfile (1/(400*(Fintype.card B : ℝ))) j := by
  have hdR : (5:ℝ)≤d := by exact_mod_cast h.2.1
  have hj := h.2.2.2.2.1
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hjs := h.2.2.2.2.2.1
  have hjd := h.2.2.2.2.2.2
  have hphys : 2*(j:ℝ)≤d+1 := by exact_mod_cast (show 2*j≤d+1 by omega)
  have hJ : 0≤(generatingPolynomial μ M b).coeff j := by
    rw [generatingPolynomial_coeff]
    exact homogeneousMoment_nonneg μ M hμ j b hb
  apply rescue_profile_from_linear_comparisons net d j t _ b hb h ht ht1 hJ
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

end PoissonReserve.R019
