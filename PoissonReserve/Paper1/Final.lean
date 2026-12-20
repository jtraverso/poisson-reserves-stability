module

public import PoissonReserve.Paper1.Final2

@[expose] public section

namespace PoissonReserve.Paper1

theorem paper1_main.{u} :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ :=
  paper1_main2

theorem paper1_gamma : paper1Target = 18351 / 200000 := rfl

end PoissonReserve.Paper1
