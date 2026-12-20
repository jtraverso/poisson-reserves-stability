module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s14 :
    ∀ d : Fin 67, ∀ j : Fin 29,
      RescueOptimizedBridgeDomain 14 d j → rescueOptimizedBridgeCheck 91 14 d j := by
  decide +kernel
end PoissonReserve.R020
