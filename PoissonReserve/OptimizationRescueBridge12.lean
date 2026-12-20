module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s12 :
    ∀ d : Fin 62, ∀ j : Fin 25,
      RescueOptimizedBridgeDomain 12 d j → rescueOptimizedBridgeCheck 91 12 d j := by
  decide +kernel
end PoissonReserve.R020
