module

public import PoissonReserve.FiniteLaw
public import PoissonReserve.ConditionalPatterns

/-! The complete deterministic row rule for the marked rescue path. -/

@[expose] public section

namespace PoissonReserve.R019

inductive RescueRowPlan where
  | empty
  | fixed (side : Bool)
  | shared (side : Bool)
  | privateBirth (side : Bool)
  deriving DecidableEq

def initialRowEdge (available opened : Bool → Bool) (chosen : Bool) : Option Bool :=
  if available chosen && opened chosen then some chosen else none

def rescueRowPlan (shared : Bool) (available opened bank : Bool → Bool)
    (chosen : Bool) : RescueRowPlan :=
  if available chosen then
    if !bank chosen || opened chosen then .fixed chosen
    else if shared && available (!chosen) then .shared (!chosen)
    else .empty
  else if available (!chosen) && !bank (!chosen) then
    if shared then .fixed (!chosen) else .privateBirth (!chosen)
  else .empty

def rescueRowOutput (plan : RescueRowPlan) (activated : Bool) : Option Bool :=
  match plan with
  | .empty => none
  | .fixed side => some side
  | .shared side | .privateBirth side => if activated then some side else none

def rowBankCompatible (available bank : Bool → Bool) : Prop :=
  ¬ (available false = true ∧ bank false = true ∧
      available true = true ∧ bank true = true)

def optionContained {α : Type*} (x y : Option α) : Prop := x = none ∨ x = y

instance (available bank : Bool → Bool) : Decidable (rowBankCompatible available bank) := by
  unfold rowBankCompatible
  infer_instance

instance {α : Type*} [DecidableEq α] (x y : Option α) : Decidable (optionContained x y) := by
  unfold optionContained
  infer_instance

theorem rescueRow_preserves_initial :
    ∀ (shared : Bool) (available opened bank : Bool → Bool) (chosen active : Bool),
      optionContained (initialRowEdge available opened chosen)
        (rescueRowOutput (rescueRowPlan shared available opened bank chosen) active) := by
  decide +kernel

theorem rescueRow_available :
    ∀ (shared : Bool) (available opened bank : Bool → Bool) (chosen active side : Bool),
      rescueRowOutput (rescueRowPlan shared available opened bank chosen) active = some side →
        available side = true := by
  decide +kernel

theorem rescueRow_preserves_bank :
    ∀ (shared : Bool) (available opened bank : Bool → Bool) (chosen active side : Bool),
      rowBankCompatible available bank →
      rescueRowOutput (rescueRowPlan shared available opened bank chosen) active = some side →
      bank side = true → initialRowEdge available opened chosen = some side := by
  decide +kernel

theorem rescueRow_monotone :
    ∀ (shared : Bool) (available opened bank : Bool → Bool) (chosen u v : Bool),
      (u = true → v = true) →
      optionContained
        (rescueRowOutput (rescueRowPlan shared available opened bank chosen) u)
        (rescueRowOutput (rescueRowPlan shared available opened bank chosen) v) := by
  decide +kernel

theorem rescueRow_candidate_safe :
    ∀ (shared : Bool) (available opened bank : Bool → Bool) (chosen side : Bool),
      rowBankCompatible available bank →
      (rescueRowPlan shared available opened bank chosen = .shared side ∨
        rescueRowPlan shared available opened bank chosen = .privateBirth side) →
      available side = true ∧ bank side = false ∧ initialRowEdge available opened chosen = none := by
  decide +kernel

end PoissonReserve.R019
