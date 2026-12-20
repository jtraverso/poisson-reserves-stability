module

public import PoissonReserve.RescueFiniteCoverage
public import PoissonReserve.RescueFiniteScalar
public import PoissonReserve.RescueFiniteLocal5
public import PoissonReserve.RescueFiniteLocal7
public import PoissonReserve.RescueFiniteLocal9
public import PoissonReserve.RescueFiniteLocal11
public import PoissonReserve.RescueFiniteLocal13
public import PoissonReserve.RescueFiniteLocal15
public import PoissonReserve.RescueFiniteLocal17
public import PoissonReserve.RescueFiniteLocal19
public import PoissonReserve.RescueFiniteLocal21
public import PoissonReserve.RescueFiniteLocal23
public import PoissonReserve.RescueFiniteLocal25
public import PoissonReserve.RescueFiniteLocal27
public import PoissonReserve.RescueFiniteLocal29
public import PoissonReserve.RescueFiniteLocal31
public import PoissonReserve.RescueFiniteLocal33
public import PoissonReserve.RescueFiniteLocal35
public import PoissonReserve.RescueFiniteLocal37
public import PoissonReserve.RescueFiniteLocal39
public import PoissonReserve.RescueFiniteLocal41
public import PoissonReserve.RescueFiniteLocal43
public import PoissonReserve.RescueFiniteLocal45
public import PoissonReserve.RescueFiniteLocal47


@[expose] public section

namespace PoissonReserve.R019

theorem rescue_finite_local_check (s d j : ℕ) (h : RescueFiniteDomain s d j) :
    RescueFiniteLocalCheck d j := by
  have hs := h.1
  have hs14 := h.2.1
  have hd5 := h.2.2.1
  have hodd := h.2.2.2.2.1
  have hj2 := h.2.2.2.2.2.2.1
  have hjs := h.2.2.2.2.2.2.2.1
  have hcut49 : rescueFiniteCutoff s ≤ 49 := by
    interval_cases s <;> norm_num [rescueFiniteCutoff]
  have hd49 : d < 49 := h.2.2.2.2.2.1.trans_le hcut49
  have hj29 : j < 29 := by omega
  have hs15 : s < 15 := by omega
  have hmax := rescue_finite_degree_bound_checked ⟨s, hs15⟩ ⟨d, hd49⟩ ⟨j, hj29⟩ h
  change j ≤ rescueFiniteMaxDegree d at hmax
  interval_cases d <;> norm_num [rescueFiniteMaxDegree] at hmax hodd
  · exact rescue_finite_local_d5 j hj2 hmax
  · exact rescue_finite_local_d7 j hj2 hmax
  · exact rescue_finite_local_d9 j hj2 hmax
  · exact rescue_finite_local_d11 j hj2 hmax
  · exact rescue_finite_local_d13 j hj2 hmax
  · exact rescue_finite_local_d15 j hj2 hmax
  · exact rescue_finite_local_d17 j hj2 hmax
  · exact rescue_finite_local_d19 j hj2 hmax
  · exact rescue_finite_local_d21 j hj2 hmax
  · exact rescue_finite_local_d23 j hj2 hmax
  · exact rescue_finite_local_d25 j hj2 hmax
  · exact rescue_finite_local_d27 j hj2 hmax
  · exact rescue_finite_local_d29 j hj2 hmax
  · exact rescue_finite_local_d31 j hj2 hmax
  · exact rescue_finite_local_d33 j hj2 hmax
  · exact rescue_finite_local_d35 j hj2 hmax
  · exact rescue_finite_local_d37 j hj2 hmax
  · exact rescue_finite_local_d39 j hj2 hmax
  · exact rescue_finite_local_d41 j hj2 hmax
  · exact rescue_finite_local_d43 j hj2 hmax
  · exact rescue_finite_local_d45 j hj2 hmax
  · exact rescue_finite_local_d47 j hj2 hmax
end PoissonReserve.R019
