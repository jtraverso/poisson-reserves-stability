module

public import PoissonReserve.ConditionalBlockFactors
public import PoissonReserve.CompatibleIncidence
public import PoissonReserve.FiniteLaw
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Concrete six-injection calculation for the unrepaired redirection law. -/

@[expose] public section


open scoped BigOperators

namespace PoissonReserve.R019

abbrev InjectionState := Fin 6
abbrev LocalAssignment := Fin 2 × Fin 3

def injectionRow (u : InjectionState) (c : Fin 2) : Fin 3 :=
  match u.val, c.val with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 0 | 1, _ => 2
  | 2, 0 => 1 | 2, _ => 0
  | 3, 0 => 1 | 3, _ => 2
  | 4, 0 => 2 | 4, _ => 0
  | _, 0 => 2 | _, _ => 1

def omittedRow (u : InjectionState) : Fin 3 :=
  match u.val with | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | _ => 0

theorem injection_injective : ∀ u : InjectionState, Function.Injective (injectionRow u) := by
  decide +kernel

theorem omitted_not_in_image :
    ∀ (u : InjectionState) (c : Fin 2), injectionRow u c ≠ omittedRow u := by
  decide +kernel

theorem injection_states_distinct : Function.Injective injectionRow := by
  decide +kernel

def realizesAssignments (D : Finset LocalAssignment) (u : InjectionState) : Prop :=
  ∀ p ∈ D, injectionRow u p.1 = p.2

instance (D : Finset LocalAssignment) (u : InjectionState) :
    Decidable (realizesAssignments D u) := by
  unfold realizesAssignments
  infer_instance

def localAssignmentsCompatible (D : Finset LocalAssignment) (L : Finset (Fin 3)) : Prop :=
  D.card ≤ 2 ∧ D.card + L.card ≤ 3 ∧
  (∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 ∨ p.2 = q.2 → p = q) ∧
  (∀ p ∈ D, p.2 ∉ L)

instance (D : Finset LocalAssignment) (L : Finset (Fin 3)) :
    Decidable (localAssignmentsCompatible D L) := by
  unfold localAssignmentsCompatible
  infer_instance

def localBaseCoefficient (D : Finset LocalAssignment) : ℚ :=
  (∑ u : InjectionState, if realizesAssignments D u then 1 else 0) / 6

def localIncomingCoefficient (D : Finset LocalAssignment) (L : Finset (Fin 3)) : ℚ :=
  (∑ u : InjectionState,
    if realizesAssignments D u ∧ omittedRow u ∈ L then 1 else 0) / 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem six_injection_coefficient_identity :
    ∀ (D : Finset LocalAssignment) (L : Finset (Fin 3)),
      localAssignmentsCompatible D L →
      localBaseCoefficient D = 1/(Nat.descFactorial 3 D.card : ℚ) ∧
      localIncomingCoefficient D L =
        (L.card : ℚ)/((3-(D.card : ℚ))*(Nat.descFactorial 3 D.card : ℚ)) := by
  decide +kernel

noncomputable section

def localInjectionMoment (D : Finset LocalAssignment) (L : Finset (Fin 3)) (h : ℝ) : ℝ :=
  ∑ u : InjectionState, if realizesAssignments D u then
    (1/6)*(1+h*(if omittedRow u ∈ L then 1 else 0)) else 0

theorem localInjectionMoment_affine (D : Finset LocalAssignment) (L : Finset (Fin 3))
    (h : ℝ) :
    localInjectionMoment D L h = (localBaseCoefficient D : ℝ) +
      h*(localIncomingCoefficient D L : ℝ) := by
  unfold localInjectionMoment localBaseCoefficient localIncomingCoefficient
  push_cast
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> simp_all
  ring

theorem localInjectionMoment_factor (D : Finset LocalAssignment) (L : Finset (Fin 3))
    (hc : localAssignmentsCompatible D L) (h : ℝ) :
    localInjectionMoment D L h = PoissonReserve.R018.blockFactor D.card L.card h := by
  rw [localInjectionMoment_affine]
  obtain ⟨hb, hi⟩ := six_injection_coefficient_identity D L hc
  rw [hb, hi]
  push_cast
  unfold PoissonReserve.R018.blockFactor
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem omission_product (L : Finset (Fin 3)) (u : InjectionState) (h : ℝ) :
    (∏ r ∈ L, (1+h*(if omittedRow u = r then 1 else 0))) =
      1+h*(if omittedRow u ∈ L then 1 else 0) := by
  classical
  by_cases hu : omittedRow u ∈ L
  · rw [Finset.prod_eq_single (omittedRow u)]
    · simp [hu]
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun hnot => (hnot hu).elim
  · have he : ∀ r ∈ L, omittedRow u ≠ r := by
      intro r hr heq
      exact hu (heq ▸ hr)
    simp only [hu, ite_false, mul_zero, add_zero]
    apply Finset.prod_eq_one
    intro r hr
    simp [he r hr]

def productInjectionMoment {B : Type*} [Fintype B] [DecidableEq B]
    (D : B → Finset LocalAssignment) (L : B → Finset (Fin 3)) (h : ℝ) : ℝ :=
  ∑ u : B → InjectionState, ∏ b,
    if realizesAssignments (D b) (u b) then
      (1/6)*(1+h*(if omittedRow (u b) ∈ L b then 1 else 0)) else 0

theorem independent_injection_factorization {B : Type*} [Fintype B] [DecidableEq B]
    (D : B → Finset LocalAssignment) (L : B → Finset (Fin 3))
    (hc : ∀ b, localAssignmentsCompatible (D b) (L b)) (h : ℝ) :
    productInjectionMoment D L h =
      ∏ b, PoissonReserve.R018.blockFactor (D b).card (L b).card h := by
  unfold productInjectionMoment
  rw [← Fintype.prod_sum (fun (b : B) (v : InjectionState) =>
    if realizesAssignments (D b) v then
      (1/6 : ℝ)*(1+h*(if omittedRow v ∈ L b then 1 else 0)) else 0)]
  apply Finset.prod_congr rfl
  intro b _
  exact localInjectionMoment_factor (D b) (L b) (hc b) h

open scoped PoissonReserve.WeightNumerals in
def injectionProductWeight {B : Type*} [Fintype B] (_u : B → InjectionState) : ℝ :=
  ∏ _b : B, (1/6 : ℝ)

theorem injectionProductWeight_probability {B : Type*} [Fintype B] [DecidableEq B] :
    PoissonReserve.probabilityWeights (@injectionProductWeight B _) := by
  constructor
  · intro u
    exact Finset.prod_nonneg (fun _ _ => by norm_num)
  · unfold injectionProductWeight
    rw [← Fintype.prod_sum (fun (_ : B) (_ : InjectionState) => (1/6 : ℝ))]
    simp

open scoped PoissonReserve.WeightNumerals in
def rowChoiceWeight (rate : ℝ) (z : Bool × Bool) : ℝ :=
  (1/2)*(if z.2 then rate else 1-rate)

def rowSelected (omits : Bool) (z : Bool × Bool) : Prop :=
  z.1 = true ∨ (z.1 = false ∧ omits = true ∧ z.2 = true)

instance (omits : Bool) (z : Bool × Bool) : Decidable (rowSelected omits z) :=
  inferInstanceAs (Decidable (z.1 = true ∨ (z.1 = false ∧ omits = true ∧ z.2 = true)))

theorem rowChoiceWeight_total (rate : ℝ) : ∑ z, rowChoiceWeight rate z = 1 := by
  simp [rowChoiceWeight, Fintype.sum_prod_type]

theorem rowChoiceWeight_probability (rate : ℝ) (h0 : 0 ≤ rate) (h1 : rate ≤ 1) :
    PoissonReserve.probabilityWeights (rowChoiceWeight rate) := by
  refine ⟨?_, rowChoiceWeight_total rate⟩
  intro z
  unfold rowChoiceWeight
  split_ifs <;> positivity

theorem rowSelected_mass (rate : ℝ) (omits : Bool) :
    (∑ z, if rowSelected omits z then rowChoiceWeight rate z else 0) =
      (1+rate*(if omits then 1 else 0))/2 := by
  cases omits <;> simp [rowSelected, rowChoiceWeight, Fintype.sum_prod_type] <;> ring

def productChoiceWeight {E S : Type*} [Fintype E] (w : E → S → ℝ)
    (z : E → S) : ℝ := ∏ e, w e (z e)

def selectedChoices {E S : Type*} [Fintype E] [DecidableEq E]
    (accepts : E → S → Prop) (z : E → S) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => accepts e (z e))

theorem productChoiceWeight_probability {E S : Type*} [Fintype E] [DecidableEq E]
    [Fintype S] (w : E → S → ℝ) (hw : ∀ e, PoissonReserve.probabilityWeights (w e)) :
    PoissonReserve.probabilityWeights (productChoiceWeight w) := by
  classical
  constructor
  · intro z
    exact Finset.prod_nonneg (fun e _ => (hw e).1 (z e))
  · unfold productChoiceWeight
    rw [← Fintype.prod_sum w]
    simp only [(hw _).2, Finset.prod_const_one]

theorem productChoice_inclusion {E S : Type*} [Fintype E] [DecidableEq E] [Fintype S]
    (w : E → S → ℝ) (accepts : E → S → Prop) [∀ e z, Decidable (accepts e z)]
    (A : Finset E) :
    PoissonReserve.inclusionMass (productChoiceWeight w) (selectedChoices accepts) A =
      ∏ e, ∑ z : S, if e ∈ A → accepts e z then w e z else 0 := by
  classical
  unfold PoissonReserve.inclusionMass productChoiceWeight selectedChoices
  calc
    _ = ∑ z : E → S, ∏ e, if e ∈ A → accepts e (z e) then w e (z e) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.prod_ite_zero]
      simp [Finset.subset_iff]
    _ = _ := (Fintype.prod_sum (fun e z => if e ∈ A → accepts e z then w e z else 0)).symm

theorem productChoice_inclusion_normalized {E S : Type*} [Fintype E] [DecidableEq E]
    [Fintype S] (w : E → S → ℝ) (accepts : E → S → Prop)
    [∀ e z, Decidable (accepts e z)] (A : Finset E)
    (hw : ∀ e, ∑ z, w e z = 1) :
    PoissonReserve.inclusionMass (productChoiceWeight w) (selectedChoices accepts) A =
      ∏ e ∈ A, ∑ z : S, if accepts e z then w e z else 0 := by
  classical
  rw [productChoice_inclusion]
  rw [← Finset.prod_subset (Finset.subset_univ A)]
  · apply Finset.prod_congr rfl
    intro e he
    simp [he]
  · intro e _ he
    simp [he, hw e]

theorem independent_row_selection {E : Type*} [Fintype E] [DecidableEq E]
    (rate : E → ℝ) (omits : E → Bool) (A : Finset E) :
    PoissonReserve.inclusionMass (productChoiceWeight (fun e => rowChoiceWeight (rate e)))
      (selectedChoices (fun e => rowSelected (omits e))) A =
      ∏ e ∈ A, (1+rate e*(if omits e then 1 else 0))/2 := by
  rw [productChoice_inclusion_normalized _ _ A (fun e => rowChoiceWeight_total (rate e))]
  apply Finset.prod_congr rfl
  intro e _
  exact rowSelected_mass (rate e) (omits e)

end
end PoissonReserve.R019
