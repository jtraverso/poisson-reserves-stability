module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s24 :
    ∀ d : Fin 87, ∀ j : Fin 49,
      RescueOptimizedBridgeDomain 24 d j → rescueOptimizedBridgeCheck 91 24 d j := by
  decide +kernel
end PoissonReserve.R020
