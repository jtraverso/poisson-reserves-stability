module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s2 :
    ∀ d : Fin 26, ∀ j : Fin 5,
      RescueOptimizedBridgeDomain 2 d j → rescueOptimizedBridgeCheck 91 2 d j := by
  decide +kernel
end PoissonReserve.R020
