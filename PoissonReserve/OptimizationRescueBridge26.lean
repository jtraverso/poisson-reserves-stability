module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s26 :
    ∀ d : Fin 91, ∀ j : Fin 53,
      RescueOptimizedBridgeDomain 26 d j → rescueOptimizedBridgeCheck 91 26 d j := by
  decide +kernel
end PoissonReserve.R020
