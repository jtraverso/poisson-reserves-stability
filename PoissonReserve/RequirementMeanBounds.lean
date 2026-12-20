module

public import PoissonReserve.RequirementPolynomialAverage


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem requirementTriggerPart_bounds (req : RescueRequirement) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ requirementTriggerPart req t ∧ requirementTriggerPart req t ≤ t := by
  unfold requirementTriggerPart
  split_ifs <;> exact ⟨by positivity,by linarith⟩

theorem requirement_own_not_trigger (shared : Bool) (available opened : Bool → Bool)
    (target : Bool) (ha : available target = true) :
    rescueRequirement shared available opened target target ≠ .trigger := by
  cases h : opened target <;> simp [rescueRequirement,ha,h]

theorem requirement_own_ordinary_lower (shared : Bool) (available opened : Bool → Bool)
    (target : Bool) (q r : ℝ) (ha : available target = true) (hq1 : q ≤ 1) :
    q ≤ requirementOrdinaryPart (rescueRequirement shared available opened target target) q r := by
  cases h : opened target
  · simp [rescueRequirement,ha,h,requirementOrdinaryPart,requirementMajorant]
  · simpa [rescueRequirement,ha,h,requirementOrdinaryPart,requirementMajorant] using hq1

theorem requirement_ordinary_mean_lower (shared : Bool) (available opened : Bool → Bool)
    (target : Bool) (q r : ℝ) (ha : available target = true)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r) :
    q/2 ≤ ∑ a : Bool, (1/2 : ℝ)*requirementOrdinaryPart
      (rescueRequirement shared available opened a target) q r := by
  have ho := requirement_own_ordinary_lower shared available opened target q r ha hq1
  have hs := Finset.single_le_sum (s := (Finset.univ : Finset Bool))
    (f := fun a => (1/2 : ℝ)*requirementOrdinaryPart (rescueRequirement shared available opened a target) q r)
    (fun a _ => mul_nonneg (by norm_num) (requirementMajorant_nonneg _ q 0 r hq le_rfl hr))
    (Finset.mem_univ target)
  linarith

theorem requirement_trigger_mean_bounds (shared : Bool) (available opened : Bool → Bool)
    (target : Bool) (t : ℝ) (ha : available target = true) (ht : 0 ≤ t) :
    0 ≤ (∑ a : Bool, (1/2 : ℝ)*requirementTriggerPart
      (rescueRequirement shared available opened a target) t) ∧
    (∑ a : Bool, (1/2 : ℝ)*requirementTriggerPart
      (rescueRequirement shared available opened a target) t) ≤ t/2 := by
  have ho : requirementTriggerPart (rescueRequirement shared available opened target target) t = 0 := by
    simp [requirementTriggerPart,requirement_own_not_trigger shared available opened target ha]
  have hother := requirementTriggerPart_bounds
    (rescueRequirement shared available opened (!target) target) t ht
  cases target <;> simp only [Fintype.sum_bool] at * <;>
    simp only [Bool.not_false,Bool.not_true] at hother <;> constructor <;> linarith

end PoissonReserve.R019
