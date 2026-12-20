module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s11 :
    ∀ d : Fin 59, ∀ j : Fin 23,
      RescueOptimizedBridgeDomain 11 d j → rescueOptimizedBridgeCheck 91 11 d j := by
  decide +kernel
end PoissonReserve.R020
