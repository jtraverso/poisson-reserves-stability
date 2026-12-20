module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s22 :
    ∀ d : Fin 83, ∀ j : Fin 45,
      RescueOptimizedBridgeDomain 22 d j → rescueOptimizedBridgeCheck 91 22 d j := by
  decide +kernel
end PoissonReserve.R020
