module

public import PoissonReserve.SymmetryProductDomination

/-! Removing all singleton completion biases in an arbitrary finite network. -/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem realIndicator_nonneg (p : Prop) : 0 ≤ realIndicator p := by
  classical
  by_cases h : p <;> simp [realIndicator, h]

variable {B V : Type*} (D : OwnedColumnData B V)

def birthAvoidance (slot : B → Bool) (birthRow : B → V) (i : B) (σ : BankState V) : ℝ :=
  realIndicator (bankPartner σ (birthRow i) ≠ D.column (i, !(slot i)))

theorem birthAvoidance_swap_other [DecidableEq V]
    (slot : B → Bool) (birthRow : B → V) (i j : B) (hij : i ≠ j)
    (hrow : ∀ t, birthRow j ≠ D.column (i, t)) (σ : BankState V) :
    birthAvoidance D slot birthRow j (bankRelabel (completionColumnSwap D i) σ) =
      birthAvoidance D slot birthRow j σ := by
  have hga : completionColumnSwap D i (birthRow j) = birthRow j :=
    Equiv.swap_apply_of_ne_of_ne (hrow false) (hrow true)
  have hmate : bankPartner (bankRelabel (completionColumnSwap D i) σ) (birthRow j) =
      completionColumnSwap D i (bankPartner σ (birthRow j)) := by
    simpa only [hga] using bankPartner_relabel (completionColumnSwap D i) σ (birthRow j)
  have heq : bankPartner (bankRelabel (completionColumnSwap D i) σ) (birthRow j) =
      D.column (j, !(slot j)) ↔ bankPartner σ (birthRow j) = D.column (j, !(slot j)) := by
    rw [hmate]
    conv_lhs => rhs; rw [← completionColumnSwap_other D i j hij (!(slot j))]
    exact (completionColumnSwap D i).injective.eq_iff
  change realIndicator (¬ bankPartner (bankRelabel (completionColumnSwap D i) σ) (birthRow j) =
      D.column (j, !(slot j))) = realIndicator (¬ bankPartner σ (birthRow j) = D.column (j, !(slot j)))
  rw [heq]

theorem marked_all_births_avoidance_domination [Fintype V] [DecidableEq V] [DecidableEq B]
    (S : Finset B) (slot : B → Bool) (birthRow : B → V)
    (hocc : ∀ i ∈ S, D.occupied i = {slot i})
    (hfree : ∀ i ∈ S, birthRow i ≠ D.row i (slot i))
    (hrows : ∀ i ∈ S, ∀ j t, birthRow i ≠ D.column (j, t))
    (w : BankState V → ℝ) (hw : ∀ σ, 0 ≤ w σ)
    (hinv : ∀ i ∈ S, ∀ σ, w (bankRelabel (completionColumnSwap D i) σ) = w σ) :
    finiteAverage (fun σ => w σ * ∏ i ∈ S,
      completionKappa D i σ * birthAvoidance D slot birthRow i σ) ≤
    finiteAverage (fun σ => w σ * ∏ i ∈ S, birthAvoidance D slot birthRow i σ) := by
  apply finiteAverage_product_domination (fun i => bankRelabel (completionColumnSwap D i))
      (fun i σ => completionKappa D i σ * birthAvoidance D slot birthRow i σ)
      (birthAvoidance D slot birthRow) S
  · intro i _ σ
    exact mul_nonneg (completionKappa_nonneg D i σ) (realIndicator_nonneg _)
  · intro i _ σ
    exact realIndicator_nonneg _
  · intro i _ j hj hij σ
    rw [completionKappa_swap_other D i j hij,
      birthAvoidance_swap_other D slot birthRow i j hij (hrows j hj i)]
  · intro i _ j hj hij σ
    exact birthAvoidance_swap_other D slot birthRow i j hij (hrows j hj i) σ
  · intro i hi u hu hui
    simpa only [birthAvoidance, mul_assoc] using
      marked_single_birth_avoidance_domination D i (slot i) (hocc i hi) (birthRow i)
        (hfree i hi) (hrows i hi i false) (hrows i hi i true) u hu hui
  · exact hw
  · exact hinv

theorem marked_repair_density_domination [Fintype V] [DecidableEq V] [DecidableEq B]
    (I J : Finset B) (hIJ : Disjoint I J) (slot : B → Bool) (birthRow : B → V)
    (hocc : ∀ i ∈ J, D.occupied i = {slot i})
    (hfree : ∀ i ∈ J, birthRow i ≠ D.row i (slot i))
    (hrows : ∀ i ∈ J, ∀ j t, birthRow i ≠ D.column (j, t))
    (w : BankState V → ℝ) (hw : ∀ σ, 0 ≤ w σ)
    (hinv : ∀ i ∈ I ∪ J, ∀ σ, w (bankRelabel (completionColumnSwap D i) σ) = w σ) :
    finiteAverage (fun σ => w σ * completionDensity D (I ∪ J) σ *
      ∏ i ∈ J, birthAvoidance D slot birthRow i σ) ≤
    finiteAverage (fun σ => w σ * ∏ i ∈ J, birthAvoidance D slot birthRow i σ) := by
  have hI : ∀ i ∈ I, ∀ σ,
      (w (bankRelabel (completionColumnSwap D i) σ) *
        ∏ j ∈ J, birthAvoidance D slot birthRow j (bankRelabel (completionColumnSwap D i) σ)) =
      w σ * ∏ j ∈ J, birthAvoidance D slot birthRow j σ := by
    intro i hi σ
    rw [hinv i (Finset.mem_union_left J hi) σ]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hij : i ≠ j := by
      intro he
      exact Finset.disjoint_left.mp hIJ hi (he ▸ hj)
    exact birthAvoidance_swap_other D slot birthRow i j hij (hrows j hj i) σ
  have hc := completionDensity_cancel_disjoint D I J hIJ
    (fun σ => w σ * ∏ i ∈ J, birthAvoidance D slot birthRow i σ) hI
  calc
    _ = finiteAverage (fun σ =>
        (w σ * ∏ i ∈ J, birthAvoidance D slot birthRow i σ) * completionDensity D (I ∪ J) σ) :=
      finiteAverage_congr (fun _ => by ring)
    _ = finiteAverage (fun σ =>
        (w σ * ∏ i ∈ J, birthAvoidance D slot birthRow i σ) * completionDensity D J σ) := hc
    _ = finiteAverage (fun σ => w σ * ∏ i ∈ J,
        completionKappa D i σ * birthAvoidance D slot birthRow i σ) := by
      apply finiteAverage_congr
      intro σ
      rw [Finset.prod_mul_distrib]
      unfold completionDensity
      ring
    _ ≤ _ := marked_all_births_avoidance_domination D J slot birthRow hocc hfree hrows
      w hw (fun i hi => hinv i (Finset.mem_union_right I hi))

end PoissonReserve.R019
