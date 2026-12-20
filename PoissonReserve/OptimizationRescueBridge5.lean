module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s5 :
    ∀ d : Fin 41, ∀ j : Fin 11,
      RescueOptimizedBridgeDomain 5 d j → rescueOptimizedBridgeCheck 91 5 d j := by
  decide +kernel
end PoissonReserve.R020
