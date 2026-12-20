module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s20 :
    ∀ d : Fin 80, ∀ j : Fin 41,
      RescueOptimizedBridgeDomain 20 d j → rescueOptimizedBridgeCheck 91 20 d j := by
  decide +kernel
end PoissonReserve.R020
