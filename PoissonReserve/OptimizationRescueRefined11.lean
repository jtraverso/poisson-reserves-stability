module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
open R019
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_refined_s11 :
    ∀ d : Fin 49, ∀ j : Fin 29,
      RescueFiniteDomain 11 d j → rescueOptimizedRefinedCheck 91 11 d j := by
  decide +kernel
end PoissonReserve.R020
