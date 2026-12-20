module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s9 :
    ∀ d : Fin 54, ∀ j : Fin 19,
      RescueOptimizedBridgeDomain 9 d j → rescueOptimizedBridgeCheck 91 9 d j := by
  decide +kernel
end PoissonReserve.R020
