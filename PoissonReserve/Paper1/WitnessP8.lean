module

public import PoissonReserve.Paper1.WitnessP8Bank
public import PoissonReserve.Paper1.Final

/-!
# P8: the interval for the common optimal constant

`commonReserveConstants` is the set of constants `g` such that both marked laws (rescue and
redirection) have the factorial reserve `g/s` for every network, bank, degree and time.
By `paper1_main` it contains `18351/200000`; by the degree-two witness and its bank limit
(`redirectionReserve_le_ceiling`) every element is at most `58/553`.  Hence the optimal common
constant `g* = sup commonReserveConstants` satisfies `18351/200000 ≤ g* ≤ 58/553`.
-/

@[expose] public section


namespace PoissonReserve.Paper1.WitnessP8

/-- Constants `g` with reserve `g/s` for both marked laws (types in `Type`). -/
def commonReserveConstants : Set ℝ :=
  {g | RescueReserve.{0} g Set.univ ∧ RedirectionReserve.{0} g Set.univ}

theorem paper1Target_mem : paper1Target ∈ commonReserveConstants := paper1_main.{0}

/-- Every common constant is at most `58/553` (the redirection law alone forces it). -/
theorem commonReserve_le (g : ℝ) (hg : g ∈ commonReserveConstants) : g ≤ 58/553 :=
  redirectionReserve_le_ceiling g Set.univ (Set.mem_univ 8) hg.2

/-- **P8.** `18351/200000 ≤ g* ≤ 58/553` for the optimal common constant
`g* = sSup commonReserveConstants`. -/
theorem optimal_common_constant_interval :
    18351/200000 ≤ sSup commonReserveConstants ∧ sSup commonReserveConstants ≤ 58/553 := by
  have hbdd : BddAbove commonReserveConstants := ⟨58/553, commonReserve_le⟩
  constructor
  · have h := le_csSup hbdd paper1Target_mem
    rwa [paper1_gamma] at h
  · exact csSup_le ⟨_, paper1Target_mem⟩ commonReserve_le

end PoissonReserve.Paper1.WitnessP8
