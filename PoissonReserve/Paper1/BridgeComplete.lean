module

public import PoissonReserve.Paper1.BridgeFiniteAll
public import PoissonReserve.Paper1.TwoSevenAll

/-!
# P6 complete: Paper 1 from the warm obligation alone

The bridge (ray `s ≥ 2`, finite rows, `s = 1`) and the rows `(s, d) = (2, 7)` (direct two-block
profile on the marked laws) are proved; Paper 1 now rests only on `WarmObligation`.
-/

@[expose] public section


namespace PoissonReserve.Paper1.RayCert
open PoissonReserve.Paper1

/-- **Paper 1 from the warm window.** -/
theorem paper1_of_warm.{u} (hw : WarmObligation.{u} paper1Target) :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ :=
  paper1_of_warm_and_27 hw rescue27 redirection27

end PoissonReserve.Paper1.RayCert
