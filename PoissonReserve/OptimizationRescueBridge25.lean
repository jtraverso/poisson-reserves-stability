module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s25 :
    ∀ d : Fin 89, ∀ j : Fin 51,
      RescueOptimizedBridgeDomain 25 d j → rescueOptimizedBridgeCheck 91 25 d j := by
  decide +kernel
end PoissonReserve.R020
