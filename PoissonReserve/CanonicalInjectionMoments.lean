module

public import PoissonReserve.MarkedRescueSampler

/-! Exact one- and two-block moments of the actual uniform six-injection product law. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {B : Type*} [Fintype B] [DecidableEq B]

theorem injection_event_factorization (A : Finset B) (P : B → InjectionState → Prop) [∀ i v, Decidable (P i v)] :
    (∑ u : B → InjectionState, if ∀ i ∈ A, P i (u i) then injectionProductWeight u else 0) =
      ∏ i ∈ A, ∑ v : InjectionState, if P i v then (1/6 : ℝ) else 0 := by
  classical
  have h := productChoice_inclusion_normalized
    (fun (_ : B) (_ : InjectionState) => (1/6 : ℝ)) P A (by intro i; norm_num)
  simpa [inclusionMass, selectedChoices, injectionProductWeight, productChoiceWeight,
    Finset.subset_iff] using h

theorem injection_single_event (i : B) (P : InjectionState → Prop) [DecidablePred P] :
    (∑ u : B → InjectionState, if P (u i) then injectionProductWeight u else 0) =
      ∑ v : InjectionState, if P v then (1/6 : ℝ) else 0 := by
  classical
  simpa using injection_event_factorization ({i} : Finset B) (fun _ => P)

theorem injection_two_events (i j : B) (hij : i ≠ j)
    (P Q : InjectionState → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ u : B → InjectionState,
      if P (u i) ∧ Q (u j) then injectionProductWeight u else 0) =
      (∑ v : InjectionState, if P v then (1/6 : ℝ) else 0) *
      (∑ v : InjectionState, if Q v then (1/6 : ℝ) else 0) := by
  classical
  have h := injection_event_factorization ({i,j} : Finset B)
    (fun k v => if k = i then P v else Q v)
  simpa [hij, Ne.symm hij] using h

omit [Fintype B] [DecidableEq B] in
theorem injection_local_assigned_mass (c : Fin 2) (r : Fin 3) :
    (∑ v : InjectionState, if injectionRow v c = r then (1/6 : ℝ) else 0) = 1/3 := by
  fin_cases c <;> fin_cases r <;> norm_num [Fin.sum_univ_succ, injectionRow]

omit [Fintype B] [DecidableEq B] in
theorem injection_local_omitted_mass (r : Fin 3) :
    (∑ v : InjectionState, if omittedRow v = r then (1/6 : ℝ) else 0) = 1/3 := by
  fin_cases r <;> norm_num [Fin.sum_univ_succ, omittedRow]

omit [Fintype B] [DecidableEq B] in
theorem injection_local_not_omitted_mass (r : Fin 3) :
    (∑ v : InjectionState, if omittedRow v ≠ r then (1/6 : ℝ) else 0) = 2/3 := by
  fin_cases r <;> norm_num [Fin.sum_univ_succ, omittedRow]

theorem injection_assigned_mass (i : B) (c : Fin 2) (r : Fin 3) :
    (∑ u : B → InjectionState,
      if injectionRow (u i) c = r then injectionProductWeight u else 0) = 1/3 := by
  rw [injection_single_event i (fun v => injectionRow v c = r), injection_local_assigned_mass]

theorem injection_assigned_omitted_mass (i j : B) (hij : i ≠ j)
    (c : Fin 2) (r q : Fin 3) :
    (∑ u : B → InjectionState,
      if injectionRow (u i) c = r ∧ omittedRow (u j) = q then injectionProductWeight u else 0) = 1/9 := by
  have h := injection_two_events i j hij (fun v => injectionRow v c = r) (fun v => omittedRow v = q)
  norm_num only [injection_local_assigned_mass, injection_local_omitted_mass] at h
  exact h

theorem injection_assigned_not_omitted_mass (i j : B) (hij : i ≠ j)
    (c : Fin 2) (r q : Fin 3) :
    (∑ u : B → InjectionState,
      if injectionRow (u i) c = r ∧ omittedRow (u j) ≠ q then injectionProductWeight u else 0) = 2/9 := by
  have h := injection_two_events i j hij (fun v => injectionRow v c = r) (fun v => omittedRow v ≠ q)
  norm_num only [injection_local_assigned_mass, injection_local_not_omitted_mass] at h
  exact h

variable {E R : Type*}

theorem canonical_available_mass (net : PhysicalIncidence E B R) (e : E) :
    (∑ u : B → InjectionState,
      if injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e
      then injectionProductWeight u else 0) = 1/3 :=
  injection_assigned_mass _ _ _

theorem canonical_available_other_omitted_mass (net : PhysicalIncidence E B R)
    (e : E) (j : B) (hj : net.requester e = some j) :
    (∑ u : B → InjectionState,
      if injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e ∧
        physicalOmittedAt net u e = true then injectionProductWeight u else 0) = 1/9 := by
  have hij : net.source e ≠ j := by
    intro h
    exact net.noLoop e (hj.trans (congrArg some h.symm))
  simpa only [physicalOmittedAt, hj, decide_eq_true_eq] using
    injection_assigned_omitted_mass (net.source e) j hij (net.column e)
      (net.slot (net.source e) e) (net.slot j e)

theorem canonical_available_other_available_mass (net : PhysicalIncidence E B R)
    (e : E) (j : B) (hj : net.requester e = some j) :
    (∑ u : B → InjectionState,
      if injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e ∧
        physicalOmittedAt net u e = false then injectionProductWeight u else 0) = 2/9 := by
  have hij : net.source e ≠ j := by
    intro h
    exact net.noLoop e (hj.trans (congrArg some h.symm))
  simpa only [physicalOmittedAt, hj, decide_eq_false_iff_not] using
    injection_assigned_not_omitted_mass (net.source e) j hij (net.column e)
      (net.slot (net.source e) e) (net.slot j e)

omit [Fintype B] [DecidableEq B] in
theorem boolColumn_columnBool (c : Fin 2) : boolColumn (columnBool c) = c := by
  fin_cases c <;> rfl

omit [Fintype B] [DecidableEq B] in
theorem canonicalEdge_at_iff (net : CompletePhysicalIncidence E B R)
    (u : B → InjectionState) (e : E) :
    canonicalEdge net u (net.source e) (columnBool (net.column e)) = e ↔
      injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e := by
  let f := canonicalEdge net u (net.source e) (columnBool (net.column e))
  have hf := canonicalEdge_spec net u (net.source e) (columnBool (net.column e))
  rw [boolColumn_columnBool] at hf
  constructor
  · intro h
    rw [h] at hf
    exact hf.2.1.symm
  · intro h
    apply net.edge_ext f e hf.1 hf.2.2
    apply (net.rowSlot (net.source e) f e (Or.inl hf.1) (Or.inl rfl)).mp
    exact hf.2.1.trans h

end PoissonReserve.R019
