module

public import PoissonReserve.Paper1.BridgeComplete
public import PoissonReserve.Paper1.WarmMerge2.All

@[expose] public section

/-!
# Paper 1: main theorem, alternative assembly

Same statement as `paper1_main` (`Final.lean`); the warm window comes from the re-covered atlas
`WarmMerge2` (fewer records, covering tree rebuilt from the record boxes).
-/

namespace PoissonReserve.Paper1

theorem paper1_main2.{u} :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ :=
  RayCert.paper1_of_warm WarmMerge2.warm_obligation2

end PoissonReserve.Paper1
