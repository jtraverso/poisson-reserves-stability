module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s3 :
    ∀ d : Fin 32, ∀ j : Fin 7,
      RescueOptimizedBridgeDomain 3 d j → rescueOptimizedBridgeCheck 91 3 d j := by
  decide +kernel
end PoissonReserve.R020
