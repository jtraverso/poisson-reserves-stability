module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s1 :
    ∀ d : Fin 19, ∀ j : Fin 3,
      RescueOptimizedBridgeDomain 1 d j → rescueOptimizedBridgeCheck 91 1 d j := by
  decide +kernel
end PoissonReserve.R020
