module

public import PoissonReserve.MarkedRescueSampler
public import PoissonReserve.ProductClockCoupling
public import PoissonReserve.RedirectionOptimization


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

section Generic
variable {Γ Λ : Type*} [Fintype Γ] [Fintype Λ]

theorem dependentProduct_probability (μ : Γ → ℝ) (ν : Γ → Λ → ℝ)
    (hμ : probabilityWeights μ) (hν : ∀ x, probabilityWeights (ν x)) :
    probabilityWeights (fun z : Γ × Λ => μ z.1 * ν z.1 z.2) := by
  constructor
  · intro z
    exact mul_nonneg (hμ.1 _) ((hν _).1 _)
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hν _).2, mul_one]
    exact hμ.2

end Generic

instance rescueBankStateDecidableEq {V : Type*} : DecidableEq (BankState V) := Classical.decEq _

abbrev MarkedBankSample (B R V : Type*) := MarkedAuxiliary B R × BankState V
abbrev MarkedRescueSample (B R V : Type*) := MarkedBankSample B R V × (R → Bool)
abbrev MarkedCoupledSample (B R V : Type*) := MarkedBankSample B R V × (R → Fin 3)

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

def markedJointWeight (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (x : MarkedBankSample B R V) : ℝ :=
  markedAuxiliaryWeight x.1 * markedBankWeight (markedOwnedColumnData net emb x.1) Finset.univ x.2

omit [Fintype E] [DecidableEq E] in
theorem markedJointWeight_probability (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)] :
    probabilityWeights (markedJointWeight net emb) := by
  exact dependentProduct_probability markedAuxiliaryWeight _ markedAuxiliaryWeight_probability
    (fun θ => markedBankWeight_probability (markedOwnedColumnData net emb θ) Finset.univ)

open scoped PoissonReserve.WeightNumerals in
def rescuePrivateClock (d t : ℝ) : ℝ := 1/3 + t/(6*d*R016.gainFactor d)

def rescueActivationRate (net : CompletePhysicalIncidence E B R) (d t : ℝ) (r : R) : ℝ :=
  if net.rowShared r then t else rescuePrivateClock d t

theorem rescuePrivateDenominator (d : ℝ) (hd : 5 ≤ d) : 3 ≤ 6*d*R016.gainFactor d := by
  have hg := R016.gain_lower_bound d hd
  have hmul := mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ R016.gainFactor d)
  nlinarith

theorem rescuePrivateClock_bounds (d t : ℝ) (hd : 5 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rescuePrivateClock d t ∧ rescuePrivateClock d t ≤ 1 := by
  have hden := rescuePrivateDenominator d hd
  have hden0 : 0 < 6*d*R016.gainFactor d := by linarith
  unfold rescuePrivateClock
  constructor
  · positivity
  · have hdiv : t/(6*d*R016.gainFactor d) ≤ 2/3 := (div_le_iff₀ hden0).2 (by nlinarith)
    linarith

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem rescueActivationRate_bounds (net : CompletePhysicalIncidence E B R)
    (d t : ℝ) (hd : 5 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) (r : R) :
    0 ≤ rescueActivationRate net d t r ∧ rescueActivationRate net d t r ≤ 1 := by
  unfold rescueActivationRate
  split_ifs
  · exact ⟨ht,ht1⟩
  · exact rescuePrivateClock_bounds d t hd ht ht1

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem rescueActivationRate_monotone (net : CompletePhysicalIncidence E B R)
    (d u v : ℝ) (hd : 5 ≤ d) (huv : u ≤ v) (r : R) :
    rescueActivationRate net d u r ≤ rescueActivationRate net d v r := by
  have hden := rescuePrivateDenominator d hd
  unfold rescueActivationRate rescuePrivateClock
  split_ifs
  · exact huv
  · have hn : 0 ≤ 6*d*R016.gainFactor d := by linarith
    linarith [div_le_div_of_nonneg_right huv hn]

def markedPathWeight (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d t : ℝ) (ω : MarkedRescueSample B R V) : ℝ :=
  markedJointWeight net emb ω.1 * clockBinaryWeight (rescueActivationRate net d t) ω.2

def markedPathOutput (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (ω : MarkedRescueSample B R V) : Finset E :=
  markedRescueOutput net emb ω.1.1 ω.1.2 ω.2

def markedPathObservation (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (ω : MarkedRescueSample B R V) : BankState V × Finset E :=
  (ω.1.2, markedPathOutput net emb ω)

def markedPathLaw (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d t : ℝ) : BankState V × Finset E → ℝ :=
  observationMass (markedPathWeight net emb d t) (markedPathObservation net emb)

omit [Fintype E] [DecidableEq E] in
theorem markedPathWeight_probability (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (d t : ℝ) (hd : 5 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    probabilityWeights (markedPathWeight net emb d t) := by
  exact dependentProduct_probability _ _ (markedJointWeight_probability net emb)
    (fun _ => clockBinaryWeight_probability _ (fun r => (rescueActivationRate_bounds net d t hd ht ht1 r).1)
      (fun r => (rescueActivationRate_bounds net d t hd ht ht1 r).2))

theorem markedPathLaw_probability (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (d t : ℝ) (hd : 5 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    probabilityWeights (markedPathLaw net emb d t) :=
  probabilityWeights_observationMass _ _ (markedPathWeight_probability net emb d t hd ht ht1)

omit [Fintype E] [DecidableEq B] in
theorem markedPath_lawCompatible (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d t : ℝ) :
    lawCompatible (physicalCompatible net.toPhysicalIncidence) (markedPathWeight net emb d t) (markedPathOutput net emb) := by
  intro ω _
  exact markedRescue_compatible net emb ω.1.1 ω.1.2 ω.2

def markedCoupledWeight (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d u v : ℝ) (ω : MarkedCoupledSample B R V) : ℝ :=
  markedJointWeight net emb ω.1 * clockProductWeight (rescueActivationRate net d u) (rescueActivationRate net d v) ω.2

def markedEarlySample (ω : MarkedCoupledSample B R V) : MarkedRescueSample B R V :=
  (ω.1, clockProductEarly ω.2)

def markedLateSample (ω : MarkedCoupledSample B R V) : MarkedRescueSample B R V :=
  (ω.1, clockProductLate ω.2)

omit [Fintype E] [DecidableEq E] in
theorem markedCoupledWeight_probability (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) [Nonempty (BankState V)]
    (d u v : ℝ) (hd : 5 ≤ d) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    probabilityWeights (markedCoupledWeight net emb d u v) := by
  exact dependentProduct_probability _ _ (markedJointWeight_probability net emb)
    (fun _ => clockProductWeight_probability _ _
      (fun r => (rescueActivationRate_bounds net d u hd hu (huv.trans hv) r).1)
      (fun r => rescueActivationRate_monotone net d u v hd huv r)
      (fun r => (rescueActivationRate_bounds net d v hd (hu.trans huv) hv r).2))

omit [Fintype E] in
theorem markedCoupled_early_marginal (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d u v : ℝ) (x : BankState V × Finset E) :
    observationMass (markedCoupledWeight net emb d u v)
      (fun ω => markedPathObservation net emb (markedEarlySample ω)) x = markedPathLaw net emb d u x := by
  have h := jointClockEarly_expectation (markedJointWeight net emb)
    (rescueActivationRate net d u) (rescueActivationRate net d v)
    (fun ω => if markedPathObservation net emb ω = x then (1 : ℝ) else 0)
  unfold markedPathLaw observationMass
  calc
    _ = ∑ z, markedCoupledWeight net emb d u v z *
        (if markedPathObservation net emb (markedEarlySample z) = x then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp
    _ = ∑ z, markedPathWeight net emb d u z *
        (if markedPathObservation net emb z = x then (1 : ℝ) else 0) := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp

omit [Fintype E] in
theorem markedCoupled_late_marginal (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d u v : ℝ) (x : BankState V × Finset E) :
    observationMass (markedCoupledWeight net emb d u v)
      (fun ω => markedPathObservation net emb (markedLateSample ω)) x = markedPathLaw net emb d v x := by
  have h := jointClockLate_expectation (markedJointWeight net emb)
    (rescueActivationRate net d u) (rescueActivationRate net d v)
    (fun ω => if markedPathObservation net emb ω = x then (1 : ℝ) else 0)
  unfold markedPathLaw observationMass
  calc
    _ = ∑ z, markedCoupledWeight net emb d u v z *
        (if markedPathObservation net emb (markedLateSample z) = x then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp
    _ = ∑ z, markedPathWeight net emb d v z *
        (if markedPathObservation net emb z = x then (1 : ℝ) else 0) := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp

def MarkedGrowth (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (x y : BankState V × Finset E) : Prop :=
  x.1 = y.1 ∧ x.2 ⊆ y.2 ∧ y.2 ∩ markedBankEdges net emb x.1 = x.2 ∩ markedBankEdges net emb x.1

omit [Fintype B] [Fintype R] [Fintype V] [DecidableEq B] [DecidableEq R] in
theorem MarkedGrowth_refl (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (x : BankState V × Finset E) : MarkedGrowth net emb x x := ⟨rfl, Finset.Subset.refl _, rfl⟩

omit [Fintype R] [Fintype V] [DecidableEq B] in
theorem markedCoupled_growth (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (ω : MarkedCoupledSample B R V) :
    MarkedGrowth net emb (markedPathObservation net emb (markedEarlySample ω))
      (markedPathObservation net emb (markedLateSample ω)) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact markedRescue_monotone net emb ω.1.1 ω.1.2 _ _ (clockProduct_monotone ω.2)
  · exact (markedRescue_preserves_marks net emb ω.1.1 ω.1.2 (clockProductLate ω.2)).trans
      (markedRescue_preserves_marks net emb ω.1.1 ω.1.2 (clockProductEarly ω.2)).symm

end PoissonReserve.R019
