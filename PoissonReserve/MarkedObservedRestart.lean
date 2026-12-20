module

public import PoissonReserve.MarkedRescueLaw
public import PoissonReserve.ObservedRestartKernel

/-! The observed-state restart for the concrete marked rescue path. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

def markedRestartKernel (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d u v : ℝ)
    (x y : BankState V × Finset E) : ℝ :=
  observedRestartKernel (markedCoupledWeight net emb d u v)
    (fun ω => markedPathObservation net emb (markedEarlySample ω))
    (fun ω => markedPathObservation net emb (markedLateSample ω)) x y

theorem markedRestart_probability (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (d u v : ℝ) (hd : 5 ≤ d) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (x : BankState V × Finset E) : probabilityWeights (markedRestartKernel net emb d u v x) := by
  constructor
  · intro y
    exact observedRestartKernel_nonneg _ _ _
      (markedCoupledWeight_probability net emb d u v hd hu huv hv).1 x y
  · exact observedRestartKernel_row _ _ _ x

theorem markedRestart_transport (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (d u v : ℝ) (hd : 5 ≤ d) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (y : BankState V × Finset E) :
    (∑ x, markedPathLaw net emb d u x * markedRestartKernel net emb d u v x y) =
      markedPathLaw net emb d v y := by
  have h := observedRestartKernel_transport (markedCoupledWeight net emb d u v)
    (fun ω => markedPathObservation net emb (markedEarlySample ω))
    (fun ω => markedPathObservation net emb (markedLateSample ω))
    (markedCoupledWeight_probability net emb d u v hd hu huv hv).1 y
  simpa only [markedCoupled_early_marginal, markedCoupled_late_marginal,
    markedRestartKernel] using h

theorem markedRestart_growth (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d u v : ℝ)
    (x y : BankState V × Finset E) (hK : markedRestartKernel net emb d u v x y ≠ 0) :
    MarkedGrowth net emb x y := by
  exact observedRestartKernel_support _ _ _ (MarkedGrowth net emb)
    (MarkedGrowth_refl net emb) (fun ω _ => markedCoupled_growth net emb ω) x y hK

end PoissonReserve.R019
