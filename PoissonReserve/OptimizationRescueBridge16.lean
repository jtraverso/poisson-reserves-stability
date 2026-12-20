module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s16 :
    ∀ d : Fin 71, ∀ j : Fin 33,
      RescueOptimizedBridgeDomain 16 d j → rescueOptimizedBridgeCheck 91 16 d j := by
  decide +kernel
end PoissonReserve.R020
