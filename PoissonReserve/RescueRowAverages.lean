module

public import PoissonReserve.RescueClocks


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def rowTargetClass (plan : RescueRowPlan) (side : Bool) : Fin 3 :=
  match plan with
  | .empty => 0
  | .fixed c => if c = side then 1 else 0
  | .shared c | .privateBirth c => if c = side then 2 else 0

def rowTargetFormula (shared : Bool) (available opened bank : Bool → Bool)
    (chosen side : Bool) : Fin 3 :=
  if chosen = side then (if !bank side || opened side then 1 else 0)
  else if available (!side) then
    (if shared && bank (!side) && !opened (!side) then 2 else 0)
  else if bank side then 0 else if shared then 1 else 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rowTargetClass_table :
    ∀ (shared : Bool) (available opened bank : Bool → Bool) (chosen side : Bool),
      available side = true →
      rowTargetClass (rescueRowPlan shared available opened bank chosen) side =
        rowTargetFormula shared available opened bank chosen side := by
  decide +kernel

def rowTargetMass (plan : RescueRowPlan) (rate : ℝ) (side : Bool) : ℝ :=
  ∑ active : Bool, if rescueRowOutput plan active = some side then binaryClockWeight rate active else 0

def rowTargetClassValue (c : Fin 3) (rate : ℝ) : ℝ :=
  if c = 1 then 1 else if c = 2 then rate else 0

theorem rowTargetMass_class (plan : RescueRowPlan) (rate : ℝ) (side : Bool) :
    rowTargetMass plan rate side = rowTargetClassValue (rowTargetClass plan side) rate := by
  cases plan with
  | empty => simp [rowTargetMass, rowTargetClassValue, rowTargetClass, rescueRowOutput]
  | fixed c =>
      by_cases hc : c = side
      · subst c
        simp [rowTargetMass, rowTargetClassValue, rowTargetClass, rescueRowOutput, binaryClockWeight]
      · simp [rowTargetMass, rowTargetClassValue, rowTargetClass, rescueRowOutput, hc]
  | shared c =>
      by_cases hc : c = side
      · subst c
        simp [rowTargetMass, rowTargetClassValue, rowTargetClass, rescueRowOutput, binaryClockWeight]
      · simp [rowTargetMass, rowTargetClassValue, rowTargetClass, rescueRowOutput, hc]
  | privateBirth c =>
      by_cases hc : c = side
      · subst c
        simp [rowTargetMass, rowTargetClassValue, rowTargetClass, rescueRowOutput, binaryClockWeight]
      · simp [rowTargetMass, rowTargetClassValue, rowTargetClass, rescueRowOutput, hc]

theorem rowTargetMass_formula (shared : Bool) (available opened bank : Bool → Bool)
    (chosen side : Bool) (rate : ℝ) (ha : available side = true) :
    rowTargetMass (rescueRowPlan shared available opened bank chosen) rate side =
      rowTargetClassValue (rowTargetFormula shared available opened bank chosen side) rate := by
  rw [rowTargetMass_class, rowTargetClass_table shared available opened bank chosen side ha]

theorem rowTargetMass_own (shared : Bool) (available opened bank : Bool → Bool)
    (side : Bool) (rate : ℝ) (ha : available side = true) :
    rowTargetMass (rescueRowPlan shared available opened bank side) rate side =
      if bank side && !opened side then 0 else 1 := by
  rw [rowTargetMass_formula shared available opened bank side side rate ha]
  cases hb : bank side <;> cases ho : opened side <;>
    simp [rowTargetFormula, rowTargetClassValue, hb, ho]

theorem rowTargetMass_opposite_present (shared : Bool) (available opened bank : Bool → Bool)
    (side : Bool) (rate : ℝ) (ha : available side = true) (ho : available (!side) = true) :
    rowTargetMass (rescueRowPlan shared available opened bank (!side)) rate side =
      if shared && bank (!side) && !opened (!side) then rate else 0 := by
  rw [rowTargetMass_formula shared available opened bank (!side) side rate ha]
  cases side <;> simp_all [rowTargetFormula, rowTargetClassValue]
  all_goals split_ifs <;> simp_all

theorem rowTargetMass_opposite_absent (shared : Bool) (available opened bank : Bool → Bool)
    (side : Bool) (rate : ℝ) (ha : available side = true) (ho : available (!side) = false) :
    rowTargetMass (rescueRowPlan shared available opened bank (!side)) rate side =
      if bank side then 0 else if shared then 1 else rate := by
  rw [rowTargetMass_formula shared available opened bank (!side) side rate ha]
  cases hb : bank side <;> cases side <;> cases shared <;>
    simp_all [rowTargetFormula, rowTargetClassValue]

end PoissonReserve.R019
