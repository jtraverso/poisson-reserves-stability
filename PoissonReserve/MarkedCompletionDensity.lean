module

public import PoissonReserve.FiniteSymmetryAveraging
public import PoissonReserve.ConcreteBankInclusions

/-! Concrete capacity-two completion likelihoods and their column symmetries. -/

@[expose] public section


noncomputable section
namespace PoissonReserve.R019
open scoped BigOperators

structure OwnedColumnData (B V : Type*) where
  column : B × Bool ↪ V
  occupied : B → Finset Bool
  row : B → Bool → V
  row_injective : ∀ i t u, t ∈ occupied i → u ∈ occupied i → row i t = row i u → t = u
  row_column_ne : ∀ i t, t ∈ occupied i → ∀ j u, row i t ≠ column (j, u)

variable {B V : Type*} (D : OwnedColumnData B V)

def completionGood (i : B) (σ : BankState V) : Prop :=
  ∃ t ∈ D.occupied i, bankPartner σ (D.row i t) = D.column (i, t)

def completionBad (i : B) (σ : BankState V) : Prop :=
  ∃ t ∈ D.occupied i, bankPartner σ (D.row i t) = D.column (i, !t)

open scoped PoissonReserve.WeightNumerals in
def completionKappa (i : B) (σ : BankState V) : ℝ :=
  @ite ℝ (completionGood D i σ) (Classical.propDecidable _) 2
    (@ite ℝ (completionBad D i σ) (Classical.propDecidable _) 0 1)

theorem completionGood_not_bad (i : B) (σ : BankState V)
    (hg : completionGood D i σ) : ¬ completionBad D i σ := by
  rintro ⟨u, hu, hbu⟩
  obtain ⟨t, ht, hgt⟩ := hg
  by_cases htu : t = u
  · subst u
    have hc := D.column.injective (hgt.symm.trans hbu)
    have hb := congrArg Prod.snd hc
    cases t <;> cases hb
  · have hnot : (!u) = t := by cases t <;> cases u <;> simp_all
    rw [hnot] at hbu
    have hr := (bankPartner_injective σ) (hgt.trans hbu.symm)
    exact htu (D.row_injective i t u ht hu hr)

theorem completionKappa_nonneg (i : B) (σ : BankState V) :
    0 ≤ completionKappa D i σ := by
  classical
  unfold completionKappa
  split_ifs <;> norm_num

def completionColumnSwap [DecidableEq V] (i : B) : V ≃ V :=
  Equiv.swap (D.column (i, false)) (D.column (i, true))

theorem completionColumnSwap_own [DecidableEq V] (i : B) (t : Bool) :
    completionColumnSwap D i (D.column (i, t)) = D.column (i, !t) := by
  cases t
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_right _ _

theorem completionColumnSwap_row [DecidableEq V] (i j : B) (t : Bool)
    (ht : t ∈ D.occupied j) : completionColumnSwap D i (D.row j t) = D.row j t := by
  exact Equiv.swap_apply_of_ne_of_ne (D.row_column_ne j t ht i false)
    (D.row_column_ne j t ht i true)

theorem completionColumnSwap_other [DecidableEq V] (i j : B) (hij : i ≠ j) (t : Bool) :
    completionColumnSwap D i (D.column (j, t)) = D.column (j, t) := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact hij (congrArg Prod.fst (D.column.injective h)).symm
  · intro h
    exact hij (congrArg Prod.fst (D.column.injective h)).symm

theorem completionGood_swap [DecidableEq V] (i : B) (σ : BankState V) :
    completionGood D i (bankRelabel (completionColumnSwap D i) σ) ↔ completionBad D i σ := by
  have hp : ∀ t ∈ D.occupied i,
      bankPartner (bankRelabel (completionColumnSwap D i) σ) (D.row i t) =
        completionColumnSwap D i (bankPartner σ (D.row i t)) := by
    intro t ht
    simpa only [completionColumnSwap_row D i i t ht] using
      bankPartner_relabel (completionColumnSwap D i) σ (D.row i t)
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [hp t ht] at h
    have he := congrArg (completionColumnSwap D i) h
    rw [completionColumnSwap_own] at he
    simpa only [completionColumnSwap, Equiv.swap_apply_self] using he
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [hp t ht, h, completionColumnSwap_own]
    cases t <;> rfl

theorem completionBad_swap [DecidableEq V] (i : B) (σ : BankState V) :
    completionBad D i (bankRelabel (completionColumnSwap D i) σ) ↔ completionGood D i σ := by
  have hp : ∀ t ∈ D.occupied i,
      bankPartner (bankRelabel (completionColumnSwap D i) σ) (D.row i t) =
        completionColumnSwap D i (bankPartner σ (D.row i t)) := by
    intro t ht
    simpa only [completionColumnSwap_row D i i t ht] using
      bankPartner_relabel (completionColumnSwap D i) σ (D.row i t)
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [hp t ht] at h
    have he := congrArg (completionColumnSwap D i) h
    rw [completionColumnSwap_own] at he
    simpa only [completionColumnSwap, Equiv.swap_apply_self, Bool.not_not] using he
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [hp t ht, h, completionColumnSwap_own]

theorem completionKappa_swap_sum [DecidableEq V] (i : B) (σ : BankState V) :
    completionKappa D i σ + completionKappa D i (bankRelabel (completionColumnSwap D i) σ) = 2 := by
  classical
  unfold completionKappa
  rw [completionGood_swap, completionBad_swap]
  by_cases hg : completionGood D i σ
  · simp [hg, completionGood_not_bad D i σ hg]
  · by_cases hb : completionBad D i σ <;> norm_num [hg, hb]

theorem completionPartner_swap_other [DecidableEq V] (i j : B) (hij : i ≠ j)
    (σ : BankState V) (t c : Bool) (ht : t ∈ D.occupied j) :
    bankPartner (bankRelabel (completionColumnSwap D i) σ) (D.row j t) = D.column (j, c) ↔
      bankPartner σ (D.row j t) = D.column (j, c) := by
  have hr : bankPartner (bankRelabel (completionColumnSwap D i) σ) (D.row j t) =
      completionColumnSwap D i (bankPartner σ (D.row j t)) := by
    simpa only [completionColumnSwap_row D i j t ht] using
      bankPartner_relabel (completionColumnSwap D i) σ (D.row j t)
  rw [hr]
  conv_lhs => rhs; rw [← completionColumnSwap_other D i j hij c]
  exact (completionColumnSwap D i).injective.eq_iff

theorem completionKappa_swap_other [DecidableEq V] (i j : B) (hij : i ≠ j)
    (σ : BankState V) :
    completionKappa D j (bankRelabel (completionColumnSwap D i) σ) = completionKappa D j σ := by
  classical
  have hg : completionGood D j (bankRelabel (completionColumnSwap D i) σ) ↔
      completionGood D j σ := by
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, (completionPartner_swap_other D i j hij σ t t ht).1 h⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, (completionPartner_swap_other D i j hij σ t t ht).2 h⟩
  have hb : completionBad D j (bankRelabel (completionColumnSwap D i) σ) ↔
      completionBad D j σ := by
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, (completionPartner_swap_other D i j hij σ t (!t) ht).1 h⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, (completionPartner_swap_other D i j hij σ t (!t) ht).2 h⟩
  simp only [completionKappa, hg, hb]

def completionDensity (S : Finset B) (σ : BankState V) : ℝ :=
  ∏ i ∈ S, completionKappa D i σ

theorem completionDensity_nonneg (S : Finset B) (σ : BankState V) :
    0 ≤ completionDensity D S σ :=
  Finset.prod_nonneg (fun i _ => completionKappa_nonneg D i σ)

theorem completionDensity_normalized [Fintype V] [DecidableEq V] [DecidableEq B]
    [Nonempty (BankState V)] (S : Finset B) :
    finiteAverage (completionDensity D S) = 1 := by
  have h := finiteAverage_cancel_product (fun i => bankRelabel (completionColumnSwap D i))
    (completionKappa D) S (fun _ => 1) (by intros; rfl)
    (fun i _ => completionKappa_swap_sum D i)
    (fun i _ j _ hij => completionKappa_swap_other D i j hij)
  change finiteAverage (fun σ => ∏ i ∈ S, completionKappa D i σ) = 1
  simpa only [one_mul, finiteAverage_one] using h

def markedBankWeight [Fintype V] (S : Finset B) (σ : BankState V) : ℝ :=
  uniformBankWeight σ * completionDensity D S σ

theorem markedBankWeight_probability [Fintype V] [DecidableEq V] [DecidableEq B]
    [Nonempty (BankState V)] (S : Finset B) :
    probabilityWeights (markedBankWeight D S) := by
  constructor
  · intro σ
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (completionDensity_nonneg D S σ)
  · simp only [markedBankWeight, uniformBankWeight, ← Finset.mul_sum]
    exact completionDensity_normalized D S

theorem completionKappa_empty (i : B) (he : D.occupied i = ∅) (σ : BankState V) :
    completionKappa D i σ = 1 := by
  simp [completionKappa, completionGood, completionBad, he]

theorem completionKappa_singleton_on_birth [DecidableEq V] (i : B) (t : Bool)
    (ht : D.occupied i = {t}) (σ : BankState V) (a : V)
    (ha : a ≠ D.row i t) (hbirth : bankPartner σ a = D.column (i, !t)) :
    completionKappa D i σ =
      1 + (if bankPartner σ (D.row i t) = D.column (i, t) then (1 : ℝ) else 0) := by
  classical
  have hn : ¬ completionBad D i σ := by
    rintro ⟨u, hu, hb⟩
    have hut : u = t := by simpa only [ht, Finset.mem_singleton] using hu
    subst u
    have hr := bankPartner_injective σ (hbirth.trans hb.symm)
    exact ha hr
  have hg : completionGood D i σ ↔ bankPartner σ (D.row i t) = D.column (i, t) := by
    simp [completionGood, ht]
  unfold completionKappa
  rw [ite_eq_right hn, hg]
  split_ifs <;> norm_num

theorem completionDensity_cancel_disjoint [Fintype V] [DecidableEq V] [DecidableEq B]
    (I J : Finset B) (hIJ : Disjoint I J) (w : BankState V → ℝ)
    (hw : ∀ i ∈ I, ∀ σ, w (bankRelabel (completionColumnSwap D i) σ) = w σ) :
    finiteAverage (fun σ => w σ * completionDensity D (I ∪ J) σ) =
      finiteAverage (fun σ => w σ * completionDensity D J σ) := by
  have hwi : ∀ i ∈ I, ∀ σ,
      (w (bankRelabel (completionColumnSwap D i) σ) *
        completionDensity D J (bankRelabel (completionColumnSwap D i) σ)) =
          w σ * completionDensity D J σ := by
    intro i hi σ
    rw [hw i hi σ]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    apply completionKappa_swap_other
    intro hij
    exact Finset.disjoint_left.mp hIJ hi (hij ▸ hj)
  have hc := finiteAverage_cancel_product (fun i => bankRelabel (completionColumnSwap D i))
    (completionKappa D) I (fun σ => w σ * completionDensity D J σ) hwi
    (fun i _ => completionKappa_swap_sum D i)
    (fun i _ j _ hij => completionKappa_swap_other D i j hij)
  calc
    _ = finiteAverage (fun σ => (w σ * completionDensity D J σ) *
        ∏ i ∈ I, completionKappa D i σ) := by
      apply finiteAverage_congr
      intro σ
      rw [completionDensity, Finset.prod_union hIJ]
      unfold completionDensity
      ring
    _ = _ := hc

def orientationAllowed (i : B) (σ : BankState V) (flip : Bool) : Prop :=
  if flip then ¬ completionGood D i σ else ¬ completionBad D i σ

def orientationCompletionWeight (i : B) (σ : BankState V) (flip : Bool) : ℝ := by
  classical
  let allowed := Finset.univ.filter (orientationAllowed D i σ)
  exact if flip ∈ allowed then (allowed.card : ℝ)⁻¹ else 0

theorem orientationCompletionWeight_false (i : B) (σ : BankState V) :
    orientationCompletionWeight D i σ false = completionKappa D i σ / 2 := by
  classical
  have hg := completionGood_not_bad D i σ
  by_cases hgood : completionGood D i σ
  · have hbad := hg hgood
    norm_num [orientationCompletionWeight, orientationAllowed, completionKappa,
      hgood, hbad, Finset.filter_insert, Finset.filter_singleton, Finset.filter_empty]
  · by_cases hbad : completionBad D i σ <;>
      norm_num [orientationCompletionWeight, orientationAllowed, completionKappa,
        hgood, hbad, Finset.filter_insert, Finset.filter_singleton, Finset.filter_empty]

end PoissonReserve.R019
