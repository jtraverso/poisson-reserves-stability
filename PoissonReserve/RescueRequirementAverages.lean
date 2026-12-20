module

public import PoissonReserve.RescueRequirements
public import PoissonReserve.BankMixedMoments


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def requirementMajorant (req : RescueRequirement) (q c r : ℝ) : ℝ :=
  match req with
  | .impossible => 0
  | .retained => 1
  | .ordinary p => if p then q*r else q
  | .trigger => c

theorem requirementMajorant_nonneg (req : RescueRequirement) (q c r : ℝ)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    0 ≤ requirementMajorant req q c r := by
  cases req with
  | impossible => exact le_rfl
  | retained => norm_num [requirementMajorant]
  | ordinary p => cases p <;> simp only [requirementMajorant, Bool.false_eq_true,
      ite_false, ite_true] <;> positivity
  | trigger => exact hc

theorem requirement_category_average (shared : Bool) (available opened : Bool → Bool)
    (target : Bool) (q c r : ℝ) (ha : available target = true)
    (hp : shared = false → available (!target) = false) :
    (∑ chosen : Bool, (1/2 : ℝ)*requirementMajorant
      (rescueRequirement shared available opened chosen target) q c r) =
    (q+(1-q)*(if opened target then 1 else 0) +
      if shared then (if available (!target) then c*(if opened (!target) then 0 else 1) else q)
      else q*r)/2 := by
  cases shared <;> cases target <;>
    cases h0 : available false <;> cases h1 : available true <;>
    cases h2 : opened false <;> cases h3 : opened true <;>
    simp_all [rescueRequirement, requirementMajorant] <;> ring

end PoissonReserve.R019
