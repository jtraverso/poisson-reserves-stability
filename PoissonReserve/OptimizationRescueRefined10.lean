module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
open R019
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_refined_s10 :
    ∀ d : Fin 49, ∀ j : Fin 29,
      RescueFiniteDomain 10 d j → rescueOptimizedRefinedCheck 91 10 d j := by
  decide +kernel
end PoissonReserve.R020
