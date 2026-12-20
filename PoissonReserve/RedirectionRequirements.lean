module

public import PoissonReserve.MarkedConditionalBankBound
public import PoissonReserve.MarkedRedirectionDisintegration

/-! Row requirements for the original redirection continuation R_h. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def repairRequirementMajorant (req : RescueRequirement) (chosen target : Bool) (q rate : ℝ) : ℝ :=
  match req with
  | .retained => 1
  | .ordinary _ => q * (if chosen = target then 1 else rate)
  | .trigger | .impossible => 0

def repairRequirementCoefficients (req : RescueRequirement) (bank : Bool → Bool)
    (chosen target : Bool) : RowCoefficients :=
  match req with
  | .retained => (1,0,0)
  | .ordinary _ => if bank target then (0,0,0)
      else if chosen = target then (1,0,0) else (0,0,1)
  | .trigger | .impossible => (0,0,0)

theorem repairRequirement_clock_exact :
    ∀ (shared : Bool) (available opened bank : Bool → Bool) (chosen target : Bool),
      clockPlanCoefficients false (rescueRowPlan false available opened bank chosen) target =
        repairRequirementCoefficients (rescueRequirement shared available opened chosen target)
          bank chosen target := by
  decide +kernel

theorem repairRequirement_probability (shared : Bool) (available opened bank : Bool → Bool)
    (chosen target : Bool) (rate : ℝ) :
    (∑ a : Bool, if rescueRowOutput (rescueRowPlan false available opened bank chosen) a = some target
      then binaryClockWeight rate a else 0) =
      evaluateRowCoefficients
        (repairRequirementCoefficients (rescueRequirement shared available opened chosen target)
          bank chosen target) rate rate := by
  have h := plan_probability_polynomial false (rescueRowPlan false available opened bank chosen)
    target rate rate
  simpa only [Bool.false_eq_true,ite_false,repairRequirement_clock_exact shared] using h

theorem repairRequirementMajorant_nonneg (req : RescueRequirement) (chosen target : Bool)
    (q rate : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ rate) :
    0 ≤ repairRequirementMajorant req chosen target q rate := by
  cases req <;> simp only [repairRequirementMajorant]
  · exact le_rfl
  · norm_num
  · split_ifs <;> positivity
  · exact le_rfl

theorem repairRequirementMajorant_survival_factor (req : RescueRequirement) (chosen target : Bool)
    (q rate : ℝ) :
    repairRequirementMajorant req chosen target q rate =
      (if ∃ p, req = .ordinary p then q else 1) *
        repairRequirementMajorant req chosen target 1 rate := by
  cases req <;> simp [repairRequirementMajorant]

variable {E B R : Type*} [Fintype B] [DecidableEq R]

def physicalRepairMajorant (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (q h : ℝ) (e : E) : ℝ :=
  repairRequirementMajorant (physicalRescueRequirement net θ e)
    (θ.2.2 (net.row e)) (net.label e) q (physicalRowRate net.toPhysicalIncidence h (net.row e))

theorem physicalRepairMajorant_nonneg (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (q h : ℝ) (e : E) (hq : 0 ≤ q) (h0 : 0 ≤ h) :
    0 ≤ physicalRepairMajorant net θ q h e := by
  apply repairRequirementMajorant_nonneg _ _ _ _ _ hq
  unfold physicalRowRate
  split_ifs <;> positivity

theorem physicalRepairMajorant_product_factor (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (S : Finset E) (q h : ℝ) :
    (∏ e ∈ S, physicalRepairMajorant net θ q h e) =
      q ^ ((S.filter (fun e => ∃ p, physicalRescueRequirement net θ e = .ordinary p)).card) *
        ∏ e ∈ S, physicalRepairMajorant net θ 1 h e := by
  classical
  unfold physicalRepairMajorant
  simp_rw [repairRequirementMajorant_survival_factor (physicalRescueRequirement net θ _) _ _ q _]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter]
  simp

end PoissonReserve.R019
