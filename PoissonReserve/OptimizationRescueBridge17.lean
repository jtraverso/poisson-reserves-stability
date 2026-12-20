module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s17 :
    ∀ d : Fin 74, ∀ j : Fin 35,
      RescueOptimizedBridgeDomain 17 d j → rescueOptimizedBridgeCheck 91 17 d j := by
  decide +kernel
end PoissonReserve.R020
