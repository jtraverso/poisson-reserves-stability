module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s7 :
    ∀ d : Fin 48, ∀ j : Fin 15,
      RescueOptimizedBridgeDomain 7 d j → rescueOptimizedBridgeCheck 91 7 d j := by
  decide +kernel
end PoissonReserve.R020
