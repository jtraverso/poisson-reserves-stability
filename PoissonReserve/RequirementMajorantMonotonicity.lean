module

public import PoissonReserve.PhysicalCategoryProducts


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem requirementMajorant_mono_trigger (req : RescueRequirement) (q c c' r : ℝ)
    (hc : c ≤ c') : requirementMajorant req q c r ≤ requirementMajorant req q c' r := by
  cases req with
  | trigger => exact hc
  | impossible => exact le_rfl
  | retained => exact le_rfl
  | ordinary p => exact le_rfl

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

theorem physicalRequirementMajorantAverage_mono (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (q c c' r : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ c) (hr : 0 ≤ r) (hcc : c ≤ c') :
    physicalRequirementMajorantAverage net S q c r ≤ physicalRequirementMajorantAverage net S q c' r := by
  classical
  unfold physicalRequirementMajorantAverage
  apply Finset.sum_le_sum
  intro θ _
  apply mul_le_mul_of_nonneg_left _ (markedAuxiliaryWeight_probability.1 θ)
  split_ifs
  · apply Finset.prod_le_prod₀
    · exact fun e _ => requirementMajorant_nonneg _ q c r hq hc hr
    · exact fun e _ => requirementMajorant_mono_trigger _ q c c' r hcc
  · exact le_rfl

end PoissonReserve.R019
