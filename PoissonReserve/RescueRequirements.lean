module

public import PoissonReserve.RescueRowProcess
public import PoissonReserve.RescueClocks


@[expose] public section

namespace PoissonReserve.R019

inductive RescueRequirement where
  | impossible
  | retained
  | ordinary (privateClock : Bool)
  | trigger
  deriving DecidableEq

def rescueRequirement (shared : Bool) (available opened : Bool → Bool)
    (chosen target : Bool) : RescueRequirement :=
  if !available target then .impossible
  else if chosen = target then
    if opened target then .retained else .ordinary false
  else if available chosen then
    if shared && !opened chosen then .trigger else .impossible
  else .ordinary (!shared)

abbrev RowCoefficients := ℚ × ℚ × ℚ

def planCoefficients (plan : RescueRowPlan) (target : Bool) : RowCoefficients :=
  match plan with
  | .empty => (0,0,0)
  | .fixed t => if t = target then (1,0,0) else (0,0,0)
  | .shared t => if t = target then (0,1,0) else (0,0,0)
  | .privateBirth t => if t = target then (0,0,1) else (0,0,0)

def requirementCoefficients (req : RescueRequirement) (bank : Bool → Bool)
    (chosen target : Bool) : RowCoefficients :=
  match req with
  | .impossible => (0,0,0)
  | .retained => (1,0,0)
  | .ordinary p => if bank target then (0,0,0)
      else if p then (0,0,1) else (1,0,0)
  | .trigger => if bank chosen then (0,1,0) else (0,0,0)

theorem rescueRequirement_exact :
    ∀ (shared : Bool) (available opened bank : Bool → Bool) (chosen target : Bool),
      rowBankCompatible available bank →
      planCoefficients (rescueRowPlan shared available opened bank chosen) target =
        requirementCoefficients (rescueRequirement shared available opened chosen target)
          bank chosen target := by
  decide +kernel

theorem rescueRequirement_retained :
    ∀ (shared : Bool) (available opened : Bool → Bool) (chosen target : Bool),
      rescueRequirement shared available opened chosen target = .retained →
      initialRowEdge available opened chosen = some target := by
  decide +kernel

theorem rescueRequirement_trigger :
    ∀ (shared : Bool) (available opened : Bool → Bool) (chosen target : Bool),
      rescueRequirement shared available opened chosen target = .trigger →
      shared = true ∧ chosen ≠ target ∧ available chosen = true ∧
        available target = true ∧ opened chosen = false := by
  decide +kernel

theorem rescueRequirement_ordinary :
    ∀ (shared : Bool) (available opened : Bool → Bool) (chosen target p : Bool),
      rescueRequirement shared available opened chosen target = .ordinary p →
      available target = true ∧ initialRowEdge available opened chosen = none := by
  decide +kernel

def clockPlanCoefficients (shared : Bool) (plan : RescueRowPlan) (target : Bool) : RowCoefficients :=
  match plan with
  | .empty => (0,0,0)
  | .fixed t => if t = target then (1,0,0) else (0,0,0)
  | .shared t | .privateBirth t => if t = target then
      (if shared then (0,1,0) else (0,0,1)) else (0,0,0)

theorem rescueRequirement_clock_exact :
    ∀ (shared : Bool) (available opened bank : Bool → Bool) (chosen target : Bool),
      rowBankCompatible available bank →
      clockPlanCoefficients shared (rescueRowPlan shared available opened bank chosen) target =
        requirementCoefficients (rescueRequirement shared available opened chosen target)
          bank chosen target := by
  decide +kernel

noncomputable def evaluateRowCoefficients (c : RowCoefficients) (t r : ℝ) : ℝ :=
  c.1 + c.2.1*t + c.2.2*r

open scoped BigOperators in
theorem plan_probability_polynomial (shared : Bool) (plan : RescueRowPlan)
    (target : Bool) (t r : ℝ) :
    (∑ a : Bool, if rescueRowOutput plan a = some target then
      binaryClockWeight (if shared then t else r) a else 0) =
      evaluateRowCoefficients (clockPlanCoefficients shared plan target) t r := by
  cases plan with
  | empty => simp [rescueRowOutput, clockPlanCoefficients, evaluateRowCoefficients]
  | fixed s =>
      cases shared <;> cases s <;> cases target <;>
        simp [rescueRowOutput, binaryClockWeight, clockPlanCoefficients, evaluateRowCoefficients]
  | shared s =>
      cases shared <;> cases s <;> cases target <;>
        simp [rescueRowOutput, binaryClockWeight, clockPlanCoefficients, evaluateRowCoefficients]
  | privateBirth s =>
      cases shared <;> cases s <;> cases target <;>
        simp [rescueRowOutput, binaryClockWeight, clockPlanCoefficients, evaluateRowCoefficients]

open scoped BigOperators in
theorem rescueRequirement_probability (shared : Bool) (available opened bank : Bool → Bool)
    (chosen target : Bool) (t r : ℝ) (hc : rowBankCompatible available bank) :
    (∑ a : Bool, if rescueRowOutput (rescueRowPlan shared available opened bank chosen) a = some target
      then binaryClockWeight (if shared then t else r) a else 0) =
      evaluateRowCoefficients
        (requirementCoefficients (rescueRequirement shared available opened chosen target)
          bank chosen target) t r := by
  rw [plan_probability_polynomial, rescueRequirement_clock_exact shared available opened bank chosen target hc]

end PoissonReserve.R019
