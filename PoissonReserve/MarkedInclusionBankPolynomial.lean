module

public import PoissonReserve.MarkedConditionalBankBound
public import PoissonReserve.MarkedMarginalDisintegration

/-! The unconditional inclusion comparison before averaging gates and row categories. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]
  [Nonempty (BankState V)]

theorem markedConditionalInclusion_bank_bound_all
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (n j : ℕ) (hV : Fintype.card V=2*n) (hn : 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) (hSj : S.card ≤ j)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
      markedConditionalInclusion net emb θ σ (2*(n : ℝ)-1) t S) ≤
      if ∀ e ∈ S, physicalCanonical net θ.1 e then
        requirementBankPolynomial (bankQ (2*(n : ℝ)-1)) (repairSurvival (2*(n : ℝ)-1) j)
          t (rescuePrivateClock (2*(n : ℝ)-1) t) (physicalRescueRequirement net θ) S
      else 0 := by
  classical
  by_cases hu : ∀ e ∈ S, physicalCanonical net θ.1 e
  · rw [ite_eq_left hu]
    exact markedConditionalInclusion_bank_bound net emb θ S hS hu n j hV hn hj hjn hSj t ht ht1
  · rw [ite_eq_right hu]
    have hex : ∃ e ∈ S, ¬physicalCanonical net θ.1 e := by
      push Not at hu
      exact hu
    obtain ⟨e,he,hue⟩ := hex
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro σ _
    rw [markedConditionalInclusion_unrealized net emb θ σ _ t S e he hue,mul_zero]

theorem markedInclusion_bank_polynomial_bound
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (n j : ℕ) (hV : Fintype.card V=2*n) (hn : 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) (hSj : S.card ≤ j)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    markedInclusion net emb (2*(n : ℝ)-1) t S ≤
      ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
        (if ∀ e ∈ S, physicalCanonical net θ.1 e then
          requirementBankPolynomial (bankQ (2*(n : ℝ)-1)) (repairSurvival (2*(n : ℝ)-1) j)
            t (rescuePrivateClock (2*(n : ℝ)-1) t) (physicalRescueRequirement net θ) S
         else 0) := by
  rw [markedInclusion_disintegrate]
  apply Finset.sum_le_sum
  intro θ _
  exact mul_le_mul_of_nonneg_left
    (markedConditionalInclusion_bank_bound_all net emb θ S hS n j hV hn hj hjn hSj t ht ht1)
    (markedAuxiliaryWeight_probability.1 θ)

end PoissonReserve.R019
