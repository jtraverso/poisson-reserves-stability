module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s19 :
    ∀ d : Fin 78, ∀ j : Fin 39,
      RescueOptimizedBridgeDomain 19 d j → rescueOptimizedBridgeCheck 91 19 d j := by
  decide +kernel
end PoissonReserve.R020
