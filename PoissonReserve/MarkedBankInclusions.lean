module

public import PoissonReserve.ConcreteCompletionPosterior

/-! Exact marked-bank inclusions from the concrete completion posterior. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {B E V : Type*} [Fintype V] [DecidableEq V] [DecidableEq B]
  [DecidableEq E] [Nonempty (BankState V)]

def markedBankEventMass (D : OwnedColumnData B V) (S : Finset B)
    (A : BankState V → Prop) : ℝ := by
  classical
  exact ∑ σ, if A σ then markedBankWeight D S σ else 0

omit [DecidableEq V] [DecidableEq B] [Nonempty (BankState V)] in
theorem markedBankEventMass_average (D : OwnedColumnData B V) (S : Finset B)
    (A : BankState V → Prop) :
    markedBankEventMass D S A =
      finiteAverage (fun σ => realIndicator (A σ) * completionDensity D S σ) := by
  classical
  unfold markedBankEventMass finiteAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : A σ <;> simp [h, realIndicator, markedBankWeight, uniformBankWeight]

theorem markedBank_bonus_inclusions (D : OwnedColumnData B V)
    (ends : E × Bool ↪ V) (I J : Finset B) (R : Finset E) (ret : B → E)
    (hIJ : Disjoint I J) (hret : Set.InjOn ret J) (hRS : Disjoint R (J.image ret))
    (hfix : ∀ i ∈ I, ∀ v ∈ bankEndpointSet ends R, completionColumnSwap D i v = v)
    (hlocal : ∀ σ, bankMatches ends R σ → ∀ i ∈ J,
      completionKappa D i σ = 1 + realIndicator
        (bankPartner σ (ends (ret i, false)) = ends (ret i, true))) :
    markedBankEventMass D (I ∪ J) (bankMatches ends R) =
      ∑ k ∈ Finset.range (J.card + 1), (J.card.choose k : ℝ) /
        bankDenominator ((Fintype.card V : ℝ) - 1) (R.card + k) := by
  rw [markedBankEventMass_average]
  have hw : ∀ i ∈ I, ∀ σ,
      realIndicator (bankMatches ends R (bankRelabel (completionColumnSwap D i) σ)) =
      realIndicator (bankMatches ends R σ) := by
    intro i hi σ
    rw [bankMatches_relabel_fixed ends R (completionColumnSwap D i) (hfix i hi) σ]
  rw [completionDensity_cancel_disjoint D I J hIJ _ hw]
  have heq : finiteAverage (fun σ => realIndicator (bankMatches ends R σ) *
        completionDensity D J σ) =
      finiteAverage (fun σ => realIndicator (bankMatches ends R σ) *
        ∏ e ∈ J.image ret, (1 + realIndicator
          (bankPartner σ (ends (e, false)) = ends (e, true)))) := by
    apply finiteAverage_congr
    intro σ
    by_cases hσ : bankMatches ends R σ
    · simp only [realIndicator, ite_eq_left hσ, one_mul]
      rw [Finset.prod_image hret]
      exact Finset.prod_congr rfl (fun i hi => hlocal σ hσ i hi)
    · simp [realIndicator, hσ]
  rw [heq, concrete_bank_bonus_moment ends R (J.image ret) hRS]
  have hc : (J.image ret).card = J.card := Finset.card_image_iff.mpr hret
  rw [hc]

theorem concrete_markedBank_birth_inclusions (D : OwnedColumnData B V)
    (ends : E × Bool ↪ V) (I J : Finset B) (R : Finset E)
    (ret born : B → E) (slot : B → Bool)
    (hIJ : Disjoint I J) (hret : Set.InjOn ret J) (hRS : Disjoint R (J.image ret))
    (hfix : ∀ i ∈ I, ∀ v ∈ bankEndpointSet ends R, completionColumnSwap D i v = v)
    (hocc : ∀ i ∈ J, D.occupied i = {slot i})
    (hrow : ∀ i ∈ J, ends (ret i, false) = D.row i (slot i))
    (hcol : ∀ i ∈ J, ends (ret i, true) = D.column (i, slot i))
    (hborn : ∀ i ∈ J, born i ∈ R)
    (hborncol : ∀ i ∈ J, ends (born i, true) = D.column (i, !(slot i))) :
    markedBankEventMass D (I ∪ J) (bankMatches ends R) =
      ∑ k ∈ Finset.range (J.card + 1), (J.card.choose k : ℝ) /
        bankDenominator ((Fintype.card V : ℝ) - 1) (R.card + k) := by
  apply markedBank_bonus_inclusions D ends I J R ret hIJ hret hRS hfix
  intro σ hσ i hi
  have hne : born i ≠ ret i := by
    intro he
    have hr : ret i ∈ R := he ▸ hborn i hi
    exact Finset.disjoint_left.mp hRS hr (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have ha : ends (born i, false) ≠ D.row i (slot i) := by
    rw [← hrow i hi]
    intro he
    exact hne (congrArg Prod.fst (ends.injective he))
  have hp : bankPartner σ (ends (born i, false)) = D.column (i, !(slot i)) := by
    rw [hσ (born i) (hborn i hi), hborncol i hi]
  rw [completionKappa_singleton_on_birth D i (slot i) (hocc i hi) σ _ ha hp]
  rw [hrow i hi, hcol i hi]
  by_cases h : bankPartner σ (D.row i (slot i)) = D.column (i, slot i) <;>
    simp [realIndicator, h]

end PoissonReserve.R019
