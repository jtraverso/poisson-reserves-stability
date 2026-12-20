module

public import PoissonReserve.PhysicalCompression


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- Any fixed-degree homogeneous bound on all compatible restrictions transports
to the full physical edge set by the certified compression argument. -/
theorem physical_scaled_coefficient_transfer (net : PhysicalIncidence E B R)
    (h α C p : ℝ) (hα : 0 < α) (j : ℕ)
    (hrestricted : ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S)
      (c : S → ℝ), (∀ e, 0 ≤ c e) →
      α * arrayCoefficient (redirectionInclusion (restrictIncidence net S hS) h) c j ≤
        C * (p*(∑ e, c e))^j)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    α * (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff j ≤
      C * (p*(∑ e, b e))^j := by
  have hM := physical_lawCompatible net h
  have hF : AffineConflict (homogeneousMoment (physicalWeight net h) (physicalOutput net) j)
      (physicalCompatible net) := by
    have heq : homogeneousMoment (physicalWeight net h) (physicalOutput net) j =
        cliquePolynomial (compatibleDegreeFamily (physicalCompatible net) j)
          (inclusionMass (physicalWeight net h) (physicalOutput net)) := by
      funext x
      exact homogeneousMoment_cliquePolynomial _ _ hM j x
    rw [heq]
    exact affineConflict_cliquePolynomial _ _ (compatibleDegreeFamily_compatible _ j)
  have hbound : homogeneousMoment (physicalWeight net h) (physicalOutput net) j b ≤
      C * (p*(∑ e, b e))^j / α := by
    apply bound_from_compatible_support hF (fun x => C * (p*x)^j/α) _ b hb
    intro c hc hcompat
    let S := support c
    have hS := compatible_support_set net c hcompat
    have hs := hrestricted S hS (fun e => c e.val) (fun e => hc e.val)
    rw [activity_sum_support c hc] at hs
    rw [← generatingPolynomial_coeff,
      physical_coefficient_restrict net h S hS c (activity_zero_off_support c hc) j]
    change _ ≤ C * (p*(∑ e, c e))^j/α
    apply (le_div_iff₀ hα).2
    simpa only [mul_comm] using hs
  rw [← generatingPolynomial_coeff] at hbound
  have hh := (le_div_iff₀ hα).1 hbound
  simpa only [mul_comm] using hh

end PoissonReserve.R019
