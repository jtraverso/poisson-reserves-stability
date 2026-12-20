module

public import PoissonReserve.Paper1.CycleNetwork

@[expose] public section

namespace PoissonReserve.Paper1
open R019

/-- The network and bank cardinalities used in the load examples are realizable. -/
theorem exists_network_48_192 :
    ∃ (E B R V : Type) (_ : Fintype E) (_ : Fintype B) (_ : Fintype R) (_ : Fintype V)
      (_ : CompletePhysicalIncidence E B R) (_ : PhysicalVertexEmbedding B R V),
      Fintype.card B = 48 ∧ Fintype.card V = 192 :=
  ⟨CycE, Fin 48, CycR, CycV, inferInstance, inferInstance, inferInstance, inferInstance,
    cycleNet, cycleEmb, cycle_card_B, cycle_card_V⟩

end PoissonReserve.Paper1
