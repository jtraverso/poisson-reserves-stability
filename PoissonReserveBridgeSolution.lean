module

public import PoissonReserve.Paper1.BridgeFiniteAll
public import PoissonReserve.Paper1.TwoSevenAll

@[expose] public section

namespace PoissonReserve.Paper1

/-- The bridge gives a reserve of 1147/(12500*s) for both laws when s < 48. -/
theorem small_block_reserves.{u} :
    RescueReserve.{u} (1147 / 12500) {s | s < 48} ∧
    RedirectionReserve.{u} (1147 / 12500) {s | s < 48} :=
  let h := RayCert.bridge_of_finite (RayCert.finiteBridge.{u})
  ⟨rescue_bridge_range27 (by norm_num) (by norm_num) h.1 rescue27,
    redirection_bridge_range27 (by norm_num) (by norm_num) h.2 redirection27⟩

end PoissonReserve.Paper1
