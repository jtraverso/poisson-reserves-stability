module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s6 :
    ∀ d : Fin 44, ∀ j : Fin 13,
      RescueOptimizedBridgeDomain 6 d j → rescueOptimizedBridgeCheck 91 6 d j := by
  decide +kernel
end PoissonReserve.R020
