module

public import PoissonReserve.MarkedArchitecturePointwise


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V Ω : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

omit [Fintype B] [Fintype R] [DecidableEq B] in
theorem physicalRowSlice_card_as_sum (net : CompletePhysicalIncidence E B R) (r : R) (S : Finset E) :
    ((physicalRowSlice net r S).card : ℝ) =
      ∑ e ∈ physicalRowEdges net r, if e ∈ S then (1 : ℝ) else 0 := by
  have heq : (physicalRowEdges net r).filter (fun e => e ∈ S) = physicalRowSlice net r S := by
    ext e
    simp [physicalRowEdges,physicalRowSlice,and_comm]
  rw [← Finset.sum_filter, heq]
  simp

omit [Fintype B] [Fintype R] [DecidableEq B] in
theorem physicalRowSlice_expectation [Fintype Ω] (net : CompletePhysicalIncidence E B R)
    (μ : Ω → ℝ) (M : Ω → Finset E) (r : R) :
    (∑ ω, μ ω * ((physicalRowSlice net r (M ω)).card : ℝ)) =
      ∑ e ∈ physicalRowEdges net r, marginalMass μ M e := by
  simp_rw [physicalRowSlice_card_as_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  unfold marginalMass inclusionMass
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Finset.singleton_subset_iff]
  split_ifs <;> simp

omit [Fintype E] [Fintype R] [Fintype V] [DecidableEq B] in
theorem markedRowSlice_clock_local (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (r : R) (a b : R → Bool) (hab : a r = b r) :
    physicalRowSlice net r (markedRescueOutput net emb θ σ a) =
      physicalRowSlice net r (markedRescueOutput net emb θ σ b) := by
  ext e
  by_cases hr : net.row e = r
  · simp only [physicalRowSlice,Finset.mem_filter,hr,and_true,markedRescue_mem_iff,
      markedRowLabels,hab]
  · simp only [physicalRowSlice,Finset.mem_filter,hr,and_false]

omit [Fintype E] [Fintype V] [DecidableEq B] in
theorem markedRowSlice_full_clock_mean (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R) (σ : BankState V)
    (d : ℝ) (hd : 5 ≤ d) (r : R) (hr : net.rowShared r = true) :
    (∑ a : R → Bool, clockBinaryWeight (rescueActivationRate net d 1) a *
      ((physicalRowSlice net r (markedRescueOutput net emb θ σ a)).card : ℝ)) =
      ((physicalRowSlice net r (markedRescueOutput net emb θ σ (fun _ => true))).card : ℝ) := by
  have hpoint : ∀ a : R → Bool, clockBinaryWeight (rescueActivationRate net d 1) a *
      ((physicalRowSlice net r (markedRescueOutput net emb θ σ a)).card : ℝ) =
      clockBinaryWeight (rescueActivationRate net d 1) a *
      ((physicalRowSlice net r (markedRescueOutput net emb θ σ (fun _ => true))).card : ℝ) := by
    intro a
    cases ha : a r with
    | true => rw [markedRowSlice_clock_local net emb θ σ r a (fun _ => true) ha]
    | false =>
        have hz : clockBinaryWeight (rescueActivationRate net d 1) a = 0 := by
          unfold clockBinaryWeight productChoiceWeight
          apply Finset.prod_eq_zero (Finset.mem_univ r)
          simp [binaryClockWeight,rescueActivationRate,hr,ha]
        rw [hz]
        ring
  simp_rw [hpoint]
  rw [← Finset.sum_mul]
  have hn := (clockBinaryWeight_probability (rescueActivationRate net d 1)
    (fun r => (rescueActivationRate_bounds net d 1 hd (by norm_num) (by norm_num) r).1)
    (fun r => (rescueActivationRate_bounds net d 1 hd (by norm_num) (by norm_num) r).2)).2
  rw [hn, one_mul]

omit [Fintype E] in
theorem markedPath_full_row_expectation (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d : ℝ) (hd : 5 ≤ d) (r : R) (hr : net.rowShared r = true) :
    (∑ ω : MarkedRescueSample B R V, markedPathWeight net emb d 1 ω *
      ((physicalRowSlice net r (markedPathOutput net emb ω)).card : ℝ)) =
      ∑ x : MarkedBankSample B R V, markedJointWeight net emb x *
        ((physicalRowSlice net r (markedRescueOutput net emb x.1 x.2 (fun _ => true))).card : ℝ) := by
  unfold markedPathWeight markedPathOutput
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,markedRowSlice_full_clock_mean net emb x.1 x.2 d hd r hr]

end PoissonReserve.R019
