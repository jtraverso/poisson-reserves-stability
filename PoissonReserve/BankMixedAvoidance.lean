module

public import PoissonReserve.BankAvoidanceAlgebra


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem bankDenominator_add (d : ℝ) (r k : ℕ) :
    bankDenominator d (r + k) = bankDenominator d r * bankDenominator (d - 2 * (r : ℝ)) k := by
  unfold bankDenominator
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

theorem bankQ_add (d : ℝ) (r k : ℕ) :
    bankQ d (r + k) = bankQ d r * bankQ (d - 2 * (r : ℝ)) k := by
  unfold bankQ
  rw [bankDenominator_add]
  simp [one_div, mul_inv_rev, mul_comm]

theorem finiteAverage_mixed_avoidance_expansion {Ω E : Type*} [Fintype Ω]
    (S : Finset E) (A : Ω → Prop) (C : E → Ω → Prop) :
    finiteAverage (fun ω => realIndicator (A ω ∧ ∀ e ∈ S, ¬C e ω)) =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card *
        finiteAverage (fun ω => realIndicator (A ω ∧ ∀ e ∈ U, C e ω)) := by
  have hp : ∀ ω, realIndicator (A ω ∧ ∀ e ∈ S, ¬C e ω) =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * realIndicator (A ω ∧ ∀ e ∈ U, C e ω) := by
    intro ω
    rw [← realIndicator_and, realIndicator_avoidance_expansion, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    rw [← realIndicator_and]
    ring
  simp_rw [hp]
  rw [finiteAverage_sum]
  apply Finset.sum_congr rfl
  intro U _
  exact finiteAverage_const_mul _ _

/-- The exact uniform-bank mixed factor used after eliminating the completion density. -/
theorem concrete_bank_mixed_avoidance {E V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] [Nonempty (BankState V)] (ends : E × Bool ↪ V)
    (F D : Finset E) (hFD : Disjoint F D) :
    bankMass (fun σ => bankMatches ends F σ ∧ bankAvoids ends D σ) =
      bankQ ((Fintype.card V : ℝ) - 1) F.card *
        bankAvoidance ((Fintype.card V : ℝ) - 1 - 2 * (F.card : ℝ)) D.card := by
  rw [← finiteAverage_indicator_bank]
  unfold bankAvoids
  rw [finiteAverage_mixed_avoidance_expansion]
  have hm : ∀ U ∈ D.powerset,
      finiteAverage (fun σ => realIndicator (bankMatches ends F σ ∧
        ∀ e ∈ U, bankPartner σ (ends (e, false)) = ends (e, true))) =
      bankQ ((Fintype.card V : ℝ) - 1) F.card *
        bankQ ((Fintype.card V : ℝ) - 1 - 2 * (F.card : ℝ)) U.card := by
    intro U hU
    have hdis : Disjoint F U := hFD.mono_right (Finset.mem_powerset.mp hU)
    have heq : (fun σ => realIndicator (bankMatches ends F σ ∧
        ∀ e ∈ U, bankPartner σ (ends (e, false)) = ends (e, true))) =
        fun σ => realIndicator (bankMatches ends (F ∪ U) σ) := by
      funext σ
      rw [bankMatches_union]
      rfl
    rw [heq, finiteAverage_indicator_bank, concrete_uniformBank_inclusions,
      Finset.card_union_of_disjoint hdis]
    exact bankQ_add _ _ _
  calc
    _ = ∑ U ∈ D.powerset, (-1 : ℝ) ^ U.card *
        (bankQ ((Fintype.card V : ℝ) - 1) F.card *
          bankQ ((Fintype.card V : ℝ) - 1 - 2 * (F.card : ℝ)) U.card) := by
      apply Finset.sum_congr rfl
      intro U hU
      rw [hm U hU]
    _ = bankQ ((Fintype.card V : ℝ) - 1) F.card *
        ∑ U ∈ D.powerset, (-1 : ℝ) ^ U.card *
          bankQ ((Fintype.card V : ℝ) - 1 - 2 * (F.card : ℝ)) U.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U _
      ring
    _ = _ := by rw [bankAvoidance_powerset]

end PoissonReserve.R019
