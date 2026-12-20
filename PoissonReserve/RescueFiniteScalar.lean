module

public import Mathlib.Tactic.IntervalCases
public import PoissonReserve.RescueFiniteScalar1
public import PoissonReserve.RescueFiniteScalar2
public import PoissonReserve.RescueFiniteScalar3
public import PoissonReserve.RescueFiniteScalar4
public import PoissonReserve.RescueFiniteScalar5
public import PoissonReserve.RescueFiniteScalar6
public import PoissonReserve.RescueFiniteScalar7
public import PoissonReserve.RescueFiniteScalar8
public import PoissonReserve.RescueFiniteScalar9
public import PoissonReserve.RescueFiniteScalar10
public import PoissonReserve.RescueFiniteScalar11
public import PoissonReserve.RescueFiniteScalar12
public import PoissonReserve.RescueFiniteScalar13
public import PoissonReserve.RescueFiniteScalar14


@[expose] public section

namespace PoissonReserve.R019

theorem rescue_finite_scalar_check (s d j : ℕ) (h : RescueFiniteDomain s d j) :
    RescueFiniteScalarCheck s d j := by
  obtain ⟨hs, hs14, hd5, hphysical, hodd, hcut, hj2, hjs, hjd⟩ := h
  have hcut49 : rescueFiniteCutoff s ≤ 49 := by
    interval_cases s <;> norm_num [rescueFiniteCutoff]
  have hd49 : d < 49 := hcut.trans_le hcut49
  have hj29 : j < 29 := by omega
  have hh : RescueFiniteDomain s (⟨d, hd49⟩ : Fin 49) (⟨j, hj29⟩ : Fin 29) :=
    ⟨hs, hs14, hd5, hphysical, hodd, hcut, hj2, hjs, hjd⟩
  interval_cases s
  · exact rescue_finite_scalar_s1 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s2 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s3 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s4 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s5 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s6 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s7 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s8 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s9 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s10 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s11 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s12 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s13 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
  · exact rescue_finite_scalar_s14 ⟨d, hd49⟩ ⟨j, hj29⟩ hh
end PoissonReserve.R019
