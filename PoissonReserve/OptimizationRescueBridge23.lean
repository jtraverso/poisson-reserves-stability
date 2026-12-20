module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s23 :
    ∀ d : Fin 85, ∀ j : Fin 47,
      RescueOptimizedBridgeDomain 23 d j → rescueOptimizedBridgeCheck 91 23 d j := by
  decide +kernel
end PoissonReserve.R020
