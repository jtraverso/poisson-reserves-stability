module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s15 :
    ∀ d : Fin 69, ∀ j : Fin 31,
      RescueOptimizedBridgeDomain 15 d j → rescueOptimizedBridgeCheck 91 15 d j := by
  decide +kernel
end PoissonReserve.R020
