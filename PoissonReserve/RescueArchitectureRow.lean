module

public import PoissonReserve.RescueRowProcess


@[expose] public section

namespace PoissonReserve.R019

/-- At full rescue, every shared row with a safe available option is covered. -/
theorem rescueRow_shared_maximal :
    ∀ (available opened bank : Bool → Bool) (chosen side : Bool),
      rowBankCompatible available bank →
      available side = true →
      (bank side = false ∨ initialRowEdge available opened chosen = some side) →
      (rescueRowOutput (rescueRowPlan true available opened bank chosen) true).isSome = true := by
  decide +kernel

/-- Full rescue covers precisely the rows admitting an architecture-safe option. -/
theorem rescueRow_shared_covers_iff :
    ∀ (available opened bank : Bool → Bool) (chosen : Bool),
      rowBankCompatible available bank →
      ((rescueRowOutput (rescueRowPlan true available opened bank chosen) true).isSome = true ↔
        ∃ side, available side = true ∧
          (bank side = false ∨ initialRowEdge available opened chosen = some side)) := by
  decide +kernel

end PoissonReserve.R019
