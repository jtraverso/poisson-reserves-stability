module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s4 :
    ∀ d : Fin 36, ∀ j : Fin 9,
      RescueOptimizedBridgeDomain 4 d j → rescueOptimizedBridgeCheck 91 4 d j := by
  decide +kernel
end PoissonReserve.R020
