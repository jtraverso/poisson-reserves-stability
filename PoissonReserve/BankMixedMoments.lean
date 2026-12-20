module

public import PoissonReserve.MarkedCompletionDensity
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Exact mixed bank moments, expanded from finite event indicators. -/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def realIndicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

theorem realIndicator_and (p q : Prop) :
    realIndicator p * realIndicator q = realIndicator (p ∧ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [realIndicator, hp, hq]

theorem realIndicator_prod {I : Type*} (S : Finset I) (A : I → Prop) :
    (∏ i ∈ S, realIndicator (A i)) = realIndicator (∀ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [realIndicator]
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, ih, realIndicator_and]
      simp only [Finset.forall_mem_insert]

theorem finiteAverage_sum {Ω I : Type*} [Fintype Ω] (S : Finset I) (f : I → Ω → ℝ) :
    finiteAverage (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, finiteAverage (f i) := by
  unfold finiteAverage
  rw [Finset.sum_comm, Finset.mul_sum]

theorem finiteAverage_indicator_bank {V : Type*} [Fintype V] (A : BankState V → Prop) :
    finiteAverage (fun σ => realIndicator (A σ)) = bankMass A := by
  classical
  unfold finiteAverage bankMass uniformBankWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : A σ <;> simp [realIndicator, h]

theorem finiteAverage_bonus_expansion {Ω I : Type*} [Fintype Ω]
    (S : Finset I) (A : Ω → Prop) (C : I → Ω → Prop) :
    finiteAverage (fun ω => realIndicator (A ω) *
      ∏ i ∈ S, (1 + realIndicator (C i ω))) =
      ∑ U ∈ S.powerset, finiteAverage (fun ω => realIndicator (A ω ∧ ∀ i ∈ U, C i ω)) := by
  classical
  simp_rw [Finset.prod_one_add, realIndicator_prod, Finset.mul_sum, realIndicator_and]
  exact finiteAverage_sum S.powerset _

theorem bankMatches_union {E V : Type*} (ends : E × Bool ↪ V)
    [DecidableEq E] (R S : Finset E) (σ : BankState V) :
    bankMatches ends (R ∪ S) σ ↔ bankMatches ends R σ ∧ bankMatches ends S σ := by
  simp only [bankMatches, Finset.forall_mem_union]

theorem concrete_bank_bonus_moment {E V : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq E] [Nonempty (BankState V)]
    (ends : E × Bool ↪ V) (R S : Finset E) (hRS : Disjoint R S) :
    finiteAverage (fun σ => realIndicator (bankMatches ends R σ) *
      ∏ e ∈ S, (1 + realIndicator (bankPartner σ (ends (e, false)) = ends (e, true)))) =
      ∑ k ∈ Finset.range (S.card + 1), (S.card.choose k : ℝ) /
        bankDenominator ((Fintype.card V : ℝ) - 1) (R.card + k) := by
  rw [finiteAverage_bonus_expansion]
  have hm : ∀ U ∈ S.powerset,
      finiteAverage (fun σ => realIndicator (bankMatches ends R σ ∧
        ∀ e ∈ U, bankPartner σ (ends (e, false)) = ends (e, true))) =
      1 / bankDenominator ((Fintype.card V : ℝ) - 1) (R.card + U.card) := by
    intro U hU
    have hu : U ⊆ S := Finset.mem_powerset.mp hU
    have hdis : Disjoint R U := hRS.mono_right hu
    have hfun : (fun σ => realIndicator (bankMatches ends R σ ∧
        ∀ e ∈ U, bankPartner σ (ends (e, false)) = ends (e, true))) =
        fun σ => realIndicator (bankMatches ends (R ∪ U) σ) := by
      funext σ
      rw [bankMatches_union]
      rfl
    rw [hfun, finiteAverage_indicator_bank, concrete_uniformBank_inclusions,
      Finset.card_union_of_disjoint hdis]
  calc
    _ = ∑ U ∈ S.powerset,
        1 / bankDenominator ((Fintype.card V : ℝ) - 1) (R.card + U.card) :=
      Finset.sum_congr rfl hm
    _ = _ := by
      rw [Finset.sum_powerset]
      apply Finset.sum_congr rfl
      intro k _
      simpa only [nsmul_eq_mul, div_eq_mul_inv, one_mul] using
        Finset.sum_powersetCard k S
          (fun j => 1 / bankDenominator ((Fintype.card V : ℝ) - 1) (R.card + j))

end PoissonReserve.R019
