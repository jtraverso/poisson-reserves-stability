module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s18 :
    ∀ d : Fin 76, ∀ j : Fin 37,
      RescueOptimizedBridgeDomain 18 d j → rescueOptimizedBridgeCheck 91 18 d j := by
  decide +kernel
end PoissonReserve.R020
