module

public import PoissonReserve.ConditionalCurvature
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FinCases

/-!
Exact finite conditional-incidence budgets for the six local pin types.
The network-to-pattern map is handled separately.
Lean's kernel checks the finite inequalities below.
-/

@[expose] public section


namespace PoissonReserve.R018

abbrev PinType := Fin 6

def pinnedOutgoing (i : PinType) : ℕ :=
  match i.val with | 2 => 1 | 4 => 1 | 5 => 2 | _ => 0
def pinnedIncoming (i : PinType) : ℕ :=
  match i.val with | 1 => 1 | 3 => 2 | 4 => 1 | _ => 0

def endpointOO (i : PinType) : ℚ :=
  match i.val with | 0 => 1/2 | 1 => 7/9 | _ => 0
def endpointOI (i : PinType) : ℚ :=
  match i.val with | 0 => 1/8 | 1 => 1/15 | 2 => 1/3 | _ => 0
def endpointII (i : PinType) : ℚ :=
  match i.val with | 0 => 1/16 | 1 => 1/25 | 2 => 1/9 | _ => 0
def optimizedWeight (i : PinType) : ℚ :=
  match i.val with | 0 => 2/3 | 2 => 15/28 | _ => 1

def IncidenceAdmissible (i j : PinType) (o z y v q : ℕ) : Prop :=
  pinnedOutgoing i + 1 + o ≤ 2 ∧
  pinnedOutgoing i + pinnedIncoming i + 1 + o + z ≤ 3 ∧
  pinnedOutgoing j + y ≤ 2 ∧
  pinnedOutgoing j + pinnedIncoming j + 1 + y + v ≤ 3 ∧
  q ≤ z ∧ q ≤ y

instance (i j : PinType) (o z y v q : ℕ) :
    Decidable (IncidenceAdmissible i j o z y v q) := by
  unfold IncidenceAdmissible
  infer_instance

def endpointIncidenceBudget (i j : PinType) (o z y v q : ℕ) : ℚ :=
  o * endpointOO i +
  (z-q) * endpointOI i / optimizedWeight i +
  q * (endpointOI i + endpointOI j + endpointOI i * endpointOI j) *
    optimizedWeight j / optimizedWeight i +
  (y-q) * endpointOI j * optimizedWeight j / optimizedWeight i +
  v * endpointII j / optimizedWeight i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_endpoint_incidence_budget :
    ∀ i j : PinType, ∀ o z y v q : Fin 3,
      IncidenceAdmissible i j o z y v q →
      endpointIncidenceBudget i j o z y v q ≤ 241/252 := by
  decide +kernel

theorem incidence_count_bounds (i j : PinType) (o z y v q : ℕ)
    (h : IncidenceAdmissible i j o z y v q) :
    o < 3 ∧ z < 3 ∧ y < 3 ∧ v < 3 ∧ q < 3 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  omega

theorem endpoint_incidence_budget (i j : PinType) (o z y v q : ℕ)
    (h : IncidenceAdmissible i j o z y v q) :
    endpointIncidenceBudget i j o z y v q ≤ 241/252 := by
  obtain ⟨ho, hz, hy, hv, hq⟩ := incidence_count_bounds i j o z y v q h
  exact finite_endpoint_incidence_budget i j ⟨o, ho⟩ ⟨z, hz⟩ ⟨y, hy⟩
    ⟨v, hv⟩ ⟨q, hq⟩ h

theorem optimized_weight_bounds (i : PinType) :
    0 < optimizedWeight i ∧ optimizedWeight i ≤ 1 := by
  fin_cases i <;> norm_num [optimizedWeight]

theorem optimized_budget_improves_original :
    (241/252 : ℚ) < 22/23 ∧ (22/23 : ℚ) < 23/24 := by
  norm_num

open scoped BigOperators

def admissiblePatternCount : ℕ :=
  ∑ i : PinType, ∑ j : PinType, ∑ o : Fin 3, ∑ z : Fin 3,
    ∑ y : Fin 3, ∑ v : Fin 3, ∑ q : Fin 3,
      if IncidenceAdmissible i j o z y v q then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem admissible_pattern_count : admissiblePatternCount = 206 := by
  decide +kernel

theorem optimized_budget_attained :
    IncidenceAdmissible 1 2 1 0 1 0 0 ∧
      endpointIncidenceBudget 1 2 1 0 1 0 0 = 241/252 := by
  norm_num [IncidenceAdmissible, endpointIncidenceBudget, pinnedOutgoing,
    pinnedIncoming, endpointOO, endpointOI, endpointII, optimizedWeight]

def pinTypeOf (k l : ℕ) : PinType :=
  if k = 0 then (if l = 0 then 0 else if l = 1 then 1 else 3)
  else if k = 1 then (if l = 0 then 2 else 4)
  else 5

theorem pinTypeOf_counts (k l : ℕ) (h : k+l ≤ 2) :
    pinnedOutgoing (pinTypeOf k l) = k ∧
      pinnedIncoming (pinTypeOf k l) = l := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
    norm_num [pinTypeOf, pinnedOutgoing, pinnedIncoming] at *

theorem pin_type_exists (k l : ℕ) (h : k+l ≤ 2) :
    ∃ i : PinType, pinnedOutgoing i = k ∧ pinnedIncoming i = l :=
  ⟨pinTypeOf k l, pinTypeOf_counts k l h⟩

end PoissonReserve.R018
