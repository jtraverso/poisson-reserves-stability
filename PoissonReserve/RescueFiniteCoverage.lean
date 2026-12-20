module

public import PoissonReserve.RescueFiniteDefinitions


@[expose] public section

namespace PoissonReserve.R019
def rescueFiniteMaxDegree (d : ℕ) : ℕ :=
  match d with
  | 5 => 2
  | 7 => 4
  | 9 => 4
  | 11 => 6
  | 13 => 6
  | 15 => 8
  | 17 => 8
  | 19 => 10
  | 21 => 10
  | 23 => 12
  | 25 => 12
  | 27 => 14
  | 29 => 14
  | 31 => 16
  | 33 => 16
  | 35 => 18
  | 37 => 18
  | 39 => 20
  | 41 => 20
  | 43 => 22
  | 45 => 22
  | 47 => 22
  | _ => 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_degree_bound_checked :
    ∀ s : Fin 15, ∀ d : Fin 49, ∀ j : Fin 29,
      RescueFiniteDomain s d j → j.val ≤ rescueFiniteMaxDegree d := by
  decide +kernel

open scoped BigOperators
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rescue_finite_case_count :
    (∑ s : Fin 15, ∑ d : Fin 49, ∑ j : Fin 29,
      if RescueFiniteDomain s d j then 1 else 0 : ℕ) = 683 := by
  decide +kernel

end PoissonReserve.R019
