module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s8 :
    ∀ d : Fin 51, ∀ j : Fin 17,
      RescueOptimizedBridgeDomain 8 d j → rescueOptimizedBridgeCheck 91 8 d j := by
  decide +kernel
end PoissonReserve.R020
