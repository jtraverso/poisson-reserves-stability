module

public import PoissonReserve.DegreeTwoRedirection
public import PoissonReserve.PhysicalCompression


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- Degree-two compression for the physical sampler, using its compatible restrictions. -/
theorem physical_degree_two_transfer (net : PhysicalIncidence E B R) (h C : ℝ)
    (hrestricted : ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S) (b : S → ℝ),
      2 * arrayCoefficient (redirectionInclusion (restrictIncidence net S hS) h) b 2 ≤
        C * (((3+h)/18)*(∑ e, b e))^2)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    2 * (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff 2 ≤
      C * (((3+h)/18)*(∑ e, b e))^2 := by
  have hM := physical_lawCompatible net h
  have hF : AffineConflict (homogeneousMoment (physicalWeight net h) (physicalOutput net) 2)
      (physicalCompatible net) := by
    have heq : homogeneousMoment (physicalWeight net h) (physicalOutput net) 2 =
        cliquePolynomial (compatibleDegreeFamily (physicalCompatible net) 2)
          (inclusionMass (physicalWeight net h) (physicalOutput net)) := by
      funext x
      exact homogeneousMoment_cliquePolynomial _ _ hM 2 x
    rw [heq]
    exact affineConflict_cliquePolynomial _ _ (compatibleDegreeFamily_compatible _ 2)
  have hbound : homogeneousMoment (physicalWeight net h) (physicalOutput net) 2 b ≤
      C * (((3+h)/18)*(∑ e, b e))^2 / 2 := by
    apply bound_from_compatible_support hF (fun x => C * (((3+h)/18)*x)^2/2) _ b hb
    intro c hc hcompat
    let S := support c
    have hS := compatible_support_set net c hcompat
    have hs := hrestricted S hS (fun e => c e.val)
    rw [activity_sum_support c hc] at hs
    rw [← generatingPolynomial_coeff,
      physical_coefficient_restrict net h S hS c (activity_zero_off_support c hc) 2]
    change _ ≤ C * (((3+h)/18)*(∑ e, c e))^2 / 2
    nlinarith
  rw [← generatingPolynomial_coeff] at hbound
  nlinarith

/-- The physical degree-two reserve, for every nonnegative activity vector. -/
theorem physical_degree_two (net : PhysicalIncidence E B R)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : 1 ≤ Fintype.card B)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    2 * (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff 2 ≤
      (1-(1/2-3*degreeTwoParameter h-degreeTwoParameter h^2)/(2*(Fintype.card B : ℝ))) *
        (((3+h)/18)*(∑ e, b e))^2 := by
  apply physical_degree_two_transfer net h _ _ b hb
  intro S hS c
  exact redirection_degree_two (restrictIncidence net S hS) h h0 h1 hs c

/-- The exact one-block factor `3/4`, on the full physical edge set. -/
theorem physical_one_block_degree_two (net : PhysicalIncidence E B R)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : Fintype.card B = 1)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    2 * (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff 2 ≤
      (3/4 : ℝ) * (((3+h)/18)*(∑ e, b e))^2 := by
  apply physical_degree_two_transfer net h (3/4) _ b hb
  intro S hS c
  exact redirection_one_block_degree_two (restrictIncidence net S hS) h h0 h1 hs c

end PoissonReserve.R019
