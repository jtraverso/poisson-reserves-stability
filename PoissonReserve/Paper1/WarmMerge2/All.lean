module

public import PoissonReserve.Paper1.WarmMerge2.Base

@[expose] public section

/-! The coverage check of the re-covered atlas and the warm obligation. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace PoissonReserve.Paper1.WarmMerge2
open PoissonReserve.Paper1

theorem warmTree2_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) regAll warmTree2 = true := by
  decide +kernel

/-- **The warm window** `49/50 ≤ u ≤ 1`, from the re-covered atlas. -/
theorem warm_obligation2.{u} : WarmObligation.{u} paper1Target :=
  warm_of_atlas3 warmRecs2 adRecs2 vRecs2 warmRecs2_ok adRecs2_ok vRecs2_ok warmTree2 warmTree2_ok

end PoissonReserve.Paper1.WarmMerge2
