module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

namespace PoissonReserve.R020
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_optimized_bridge_s21 :
    ∀ d : Fin 82, ∀ j : Fin 43,
      RescueOptimizedBridgeDomain 21 d j → rescueOptimizedBridgeCheck 91 21 d j := by
  decide +kernel
end PoissonReserve.R020
