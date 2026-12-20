module

public import PoissonReserve.RescueFiniteDefinitions


@[expose] public section

namespace PoissonReserve.R019
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_scalar_s14 :
    ∀ d : Fin 49, ∀ j : Fin 29,
      RescueFiniteDomain 14 d j → RescueFiniteScalarCheck 14 d j := by
  decide +kernel
end PoissonReserve.R019
