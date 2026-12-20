module

public import PoissonReserve.MarkedRedirectionSampler
public import PoissonReserve.MarkedObservedRestart


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem physicalRowRate_monotone (net : PhysicalIncidence E B R) (u v : ℝ) (huv : u ≤ v) (r : R) :
    physicalRowRate net u r ≤ physicalRowRate net v r := by
  unfold physicalRowRate
  split_ifs <;> linarith

def markedRedirectionWeight (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (h : ℝ) (ω : MarkedRescueSample B R V) : ℝ :=
  markedJointWeight net emb ω.1 * clockBinaryWeight (physicalRowRate net.toPhysicalIncidence h) ω.2

def markedRedirectionPathOutput (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (ω : MarkedRescueSample B R V) : Finset E :=
  markedRedirectionOutput net emb ω.1.1 ω.1.2 ω.2

def markedRedirectionObservation (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (ω : MarkedRescueSample B R V) : BankState V × Finset E :=
  (ω.1.2,markedRedirectionPathOutput net emb ω)

def markedRedirectionLaw (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (h : ℝ) : BankState V × Finset E → ℝ :=
  observationMass (markedRedirectionWeight net emb h) (markedRedirectionObservation net emb)

omit [Fintype E] [DecidableEq E] in
theorem markedRedirectionWeight_probability (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)] (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    probabilityWeights (markedRedirectionWeight net emb h) :=
  dependentProduct_probability _ _ (markedJointWeight_probability net emb)
    (fun _ => clockBinaryWeight_probability _
      (fun r => (physicalRowRate_bounds net.toPhysicalIncidence h h0 h1 r).1)
      (fun r => (physicalRowRate_bounds net.toPhysicalIncidence h h0 h1 r).2))

theorem markedRedirectionLaw_probability (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)] (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    probabilityWeights (markedRedirectionLaw net emb h) :=
  probabilityWeights_observationMass _ _ (markedRedirectionWeight_probability net emb h h0 h1)

omit [Fintype E] [DecidableEq B] in
theorem markedRedirection_lawCompatible (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (h : ℝ) :
    lawCompatible (physicalCompatible net.toPhysicalIncidence) (markedRedirectionWeight net emb h)
      (markedRedirectionPathOutput net emb) := by
  intro ω _
  exact markedRedirection_compatible net emb ω.1.1 ω.1.2 ω.2

def markedRedirectionCoupledWeight (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u v : ℝ) (ω : MarkedCoupledSample B R V) : ℝ :=
  markedJointWeight net emb ω.1 *
    clockProductWeight (physicalRowRate net.toPhysicalIncidence u) (physicalRowRate net.toPhysicalIncidence v) ω.2

omit [Fintype E] [DecidableEq E] in
theorem markedRedirectionCoupledWeight_probability (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    probabilityWeights (markedRedirectionCoupledWeight net emb u v) :=
  dependentProduct_probability _ _ (markedJointWeight_probability net emb)
    (fun _ => clockProductWeight_probability _ _
      (fun r => (physicalRowRate_bounds net.toPhysicalIncidence u hu (huv.trans hv) r).1)
      (fun r => physicalRowRate_monotone net.toPhysicalIncidence u v huv r)
      (fun r => (physicalRowRate_bounds net.toPhysicalIncidence v (hu.trans huv) hv r).2))

omit [Fintype E] in
theorem markedRedirectionCoupled_early_marginal (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u v : ℝ) (x : BankState V × Finset E) :
    observationMass (markedRedirectionCoupledWeight net emb u v)
      (fun ω => markedRedirectionObservation net emb (markedEarlySample ω)) x = markedRedirectionLaw net emb u x := by
  have hh := jointClockEarly_expectation (markedJointWeight net emb)
    (physicalRowRate net.toPhysicalIncidence u) (physicalRowRate net.toPhysicalIncidence v)
    (fun ω => if markedRedirectionObservation net emb ω = x then (1 : ℝ) else 0)
  unfold markedRedirectionLaw observationMass
  calc
    _ = ∑ z, markedRedirectionCoupledWeight net emb u v z *
        (if markedRedirectionObservation net emb (markedEarlySample z) = x then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp
    _ = ∑ z, markedRedirectionWeight net emb u z *
        (if markedRedirectionObservation net emb z = x then (1 : ℝ) else 0) := hh
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp

omit [Fintype E] in
theorem markedRedirectionCoupled_late_marginal (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u v : ℝ) (x : BankState V × Finset E) :
    observationMass (markedRedirectionCoupledWeight net emb u v)
      (fun ω => markedRedirectionObservation net emb (markedLateSample ω)) x = markedRedirectionLaw net emb v x := by
  have hh := jointClockLate_expectation (markedJointWeight net emb)
    (physicalRowRate net.toPhysicalIncidence u) (physicalRowRate net.toPhysicalIncidence v)
    (fun ω => if markedRedirectionObservation net emb ω = x then (1 : ℝ) else 0)
  unfold markedRedirectionLaw observationMass
  calc
    _ = ∑ z, markedRedirectionCoupledWeight net emb u v z *
        (if markedRedirectionObservation net emb (markedLateSample z) = x then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp
    _ = ∑ z, markedRedirectionWeight net emb v z *
        (if markedRedirectionObservation net emb z = x then (1 : ℝ) else 0) := hh
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp

omit [Fintype R] [Fintype V] [DecidableEq B] in
theorem markedRedirectionCoupled_growth (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (ω : MarkedCoupledSample B R V) :
    MarkedGrowth net emb (markedRedirectionObservation net emb (markedEarlySample ω))
      (markedRedirectionObservation net emb (markedLateSample ω)) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact markedRedirection_monotone net emb ω.1.1 ω.1.2 _ _ (clockProduct_monotone ω.2)
  · exact (markedRedirection_preserves_marks net emb ω.1.1 ω.1.2 (clockProductLate ω.2)).trans
      (markedRedirection_preserves_marks net emb ω.1.1 ω.1.2 (clockProductEarly ω.2)).symm

end PoissonReserve.R019
