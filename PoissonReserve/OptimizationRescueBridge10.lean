module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s10 :
    ∀ d : Fin 57, ∀ j : Fin 21,
      RescueOptimizedBridgeDomain 10 d j → rescueOptimizedBridgeCheck 91 10 d j := by
  decide +kernel
end PoissonReserve.R020
