module

public import PoissonReserve.MarkedBankInclusions
public import PoissonReserve.BankAvoidanceAlgebra

/-! Direct removal of completion bias by a two-column symmetry inequality. -/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem finiteAverage_mono {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ)
    (h : ∀ ω, f ω ≤ g ω) : finiteAverage f ≤ finiteAverage g := by
  unfold finiteAverage
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ => h ω))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem finiteAverage_paired_domination {Ω : Type*} [Fintype Ω]
    (g : Ω ≃ Ω) (f h : Ω → ℝ)
    (hp : ∀ ω, f ω + f (g ω) ≤ h ω + h (g ω)) : finiteAverage f ≤ finiteAverage h := by
  have hm := finiteAverage_mono (fun ω => f ω + f (g ω)) (fun ω => h ω + h (g ω)) hp
  rw [finiteAverage_add, finiteAverage_add,
    finiteAverage_equiv g f, finiteAverage_equiv g h] at hm
  linarith

theorem exclusion_swap_nonpos (f g d d' : Prop) (hf : f → ¬d') (hg : g → ¬d) :
    (realIndicator f - realIndicator g) * (realIndicator d' - realIndicator d) ≤ 0 := by
  classical
  by_cases h₁ : f <;> by_cases h₂ : g <;> by_cases h₃ : d <;> by_cases h₄ : d' <;>
    simp_all [realIndicator]

variable {B V : Type*} (D : OwnedColumnData B V)

theorem completionKappa_singleton_affine (i : B) (t : Bool)
    (ht : D.occupied i = {t}) (σ : BankState V) :
    completionKappa D i σ = 1 +
      realIndicator (bankPartner σ (D.row i t) = D.column (i, t)) -
      realIndicator (bankPartner σ (D.row i t) = D.column (i, !t)) := by
  classical
  have hgood : completionGood D i σ ↔ bankPartner σ (D.row i t) = D.column (i, t) := by
    simp [completionGood, ht]
  have hbad : completionBad D i σ ↔ bankPartner σ (D.row i t) = D.column (i, !t) := by
    simp [completionBad, ht]
  have hnot := completionGood_not_bad D i σ
  by_cases hf : completionGood D i σ <;> by_cases hg : completionBad D i σ
  · exact False.elim (hnot hf hg)
  all_goals
    have h₁ := hgood
    have h₂ := hbad
    simp_all [completionKappa, realIndicator] <;> norm_num

theorem marked_single_birth_avoidance_domination [Fintype V] [DecidableEq V]
    (i : B) (t : Bool) (ht : D.occupied i = {t}) (a : V)
    (ha : a ≠ D.row i t) (haf : a ≠ D.column (i, false)) (hat : a ≠ D.column (i, true))
    (w : BankState V → ℝ) (hw : ∀ σ, 0 ≤ w σ)
    (hinv : ∀ σ, w (bankRelabel (completionColumnSwap D i) σ) = w σ) :
    finiteAverage (fun σ => w σ * completionKappa D i σ *
      realIndicator (bankPartner σ a ≠ D.column (i, !t))) ≤
    finiteAverage (fun σ => w σ * realIndicator (bankPartner σ a ≠ D.column (i, !t))) := by
  apply finiteAverage_paired_domination (bankRelabel (completionColumnSwap D i))
  intro σ
  have hga : completionColumnSwap D i a = a := Equiv.swap_apply_of_ne_of_ne haf hat
  have hmate : bankPartner (bankRelabel (completionColumnSwap D i) σ) a =
      completionColumnSwap D i (bankPartner σ a) := by
    simpa only [hga] using bankPartner_relabel (completionColumnSwap D i) σ a
  have heq : bankPartner (bankRelabel (completionColumnSwap D i) σ) a = D.column (i, !t) ↔
      bankPartner σ a = D.column (i, t) := by
    rw [hmate, ← completionColumnSwap_own D i t]
    exact (completionColumnSwap D i).injective.eq_iff
  have havoid : realIndicator (bankPartner (bankRelabel (completionColumnSwap D i) σ) a ≠
      D.column (i, !t)) = 1 - realIndicator (bankPartner σ a = D.column (i, t)) := by
    change realIndicator (¬ bankPartner (bankRelabel (completionColumnSwap D i) σ) a =
      D.column (i, !t)) = _
    rw [heq, realIndicator_not]
  have hf : bankPartner σ (D.row i t) = D.column (i, t) →
      ¬bankPartner σ a = D.column (i, t) := by
    intro h₁ h₂
    exact ha (bankPartner_injective σ (h₂.trans h₁.symm))
  have hg : bankPartner σ (D.row i t) = D.column (i, !t) →
      ¬bankPartner σ a = D.column (i, !t) := by
    intro h₁ h₂
    exact ha (bankPartner_injective σ (h₂.trans h₁.symm))
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (hw σ)
    (exclusion_swap_nonpos _ _ _ _ hf hg)
  have hk := completionKappa_swap_sum D i σ
  have hka := completionKappa_singleton_affine D i t ht σ
  have hkval : completionKappa D i (bankRelabel (completionColumnSwap D i) σ) =
      2 - completionKappa D i σ := by linarith
  rw [hinv, havoid, realIndicator_not, hkval, hka]
  nlinarith only [hnonpos]

end PoissonReserve.R019
