module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s13 :
    ∀ d : Fin 65, ∀ j : Fin 27,
      RescueOptimizedBridgeDomain 13 d j → rescueOptimizedBridgeCheck 91 13 d j := by
  decide +kernel
end PoissonReserve.R020
