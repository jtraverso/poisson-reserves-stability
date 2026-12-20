module

public import PoissonReserve.RescueFiniteDefinitions


@[expose] public section

namespace PoissonReserve.R019
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_scalar_s1 :
    ∀ d : Fin 49, ∀ j : Fin 29,
      RescueFiniteDomain 1 d j → RescueFiniteScalarCheck 1 d j := by
  decide +kernel
end PoissonReserve.R019
