module

public import PoissonReserve.OptimizationRescueRefined1
public import PoissonReserve.OptimizationRescueRefined2
public import PoissonReserve.OptimizationRescueRefined3
public import PoissonReserve.OptimizationRescueRefined4
public import PoissonReserve.OptimizationRescueRefined5
public import PoissonReserve.OptimizationRescueRefined6
public import PoissonReserve.OptimizationRescueRefined7
public import PoissonReserve.OptimizationRescueRefined8
public import PoissonReserve.OptimizationRescueRefined9
public import PoissonReserve.OptimizationRescueRefined10
public import PoissonReserve.OptimizationRescueRefined11
public import PoissonReserve.OptimizationRescueRefined12
public import PoissonReserve.OptimizationRescueRefined13
public import PoissonReserve.OptimizationRescueRefined14
public import PoissonReserve.OptimizationRescueBridge1
public import PoissonReserve.OptimizationRescueBridge2
public import PoissonReserve.OptimizationRescueBridge3
public import PoissonReserve.OptimizationRescueBridge4
public import PoissonReserve.OptimizationRescueBridge5
public import PoissonReserve.OptimizationRescueBridge6
public import PoissonReserve.OptimizationRescueBridge7
public import PoissonReserve.OptimizationRescueBridge8
public import PoissonReserve.OptimizationRescueBridge9
public import PoissonReserve.OptimizationRescueBridge10
public import PoissonReserve.OptimizationRescueBridge11
public import PoissonReserve.OptimizationRescueBridge12
public import PoissonReserve.OptimizationRescueBridge13
public import PoissonReserve.OptimizationRescueBridge14
public import PoissonReserve.OptimizationRescueBridge15
public import PoissonReserve.OptimizationRescueBridge16
public import PoissonReserve.OptimizationRescueBridge17
public import PoissonReserve.OptimizationRescueBridge18
public import PoissonReserve.OptimizationRescueBridge19
public import PoissonReserve.OptimizationRescueBridge20
public import PoissonReserve.OptimizationRescueBridge21
public import PoissonReserve.OptimizationRescueBridge22
public import PoissonReserve.OptimizationRescueBridge23
public import PoissonReserve.OptimizationRescueBridge24
public import PoissonReserve.OptimizationRescueBridge25
public import PoissonReserve.OptimizationRescueBridge26


@[expose] public section

namespace PoissonReserve.R020
open R019

theorem rescue_optimized_refined_check (s d j : ℕ) (h : RescueFiniteDomain s d j) :
    rescueOptimizedRefinedCheck 91 s d j := by
  obtain ⟨hs,hs14,hd5,hphysical,hodd,hcut,hj2,hjs,hjd⟩ := h
  have hcut49 : rescueFiniteCutoff s≤49 := by
    interval_cases s <;> norm_num [rescueFiniteCutoff]
  have hd49 : d<49 := hcut.trans_le hcut49
  have hj29 : j<29 := by omega
  have hh : RescueFiniteDomain s (⟨d,hd49⟩ : Fin 49) (⟨j,hj29⟩ : Fin 29) :=
    ⟨hs,hs14,hd5,hphysical,hodd,hcut,hj2,hjs,hjd⟩
  interval_cases s
  · exact rescue_optimized_refined_s1 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s2 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s3 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s4 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s5 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s6 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s7 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s8 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s9 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s10 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s11 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s12 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s13 ⟨d,hd49⟩ ⟨j,hj29⟩ hh
  · exact rescue_optimized_refined_s14 ⟨d,hd49⟩ ⟨j,hj29⟩ hh

theorem rescue_optimized_bridge_check (s d j : ℕ) (h : RescueOptimizedBridgeDomain s d j) :
    rescueOptimizedBridgeCheck 91 s d j := by
  have hs:=h.1.1
  have hs26:=h.2.1
  have hcut:=h.2.2.1
  have hjs:=h.1.2.2.2.2.2.1
  interval_cases s
  · exact rescue_optimized_bridge_s1 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s2 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s3 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s4 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s5 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s6 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s7 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s8 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s9 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s10 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s11 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s12 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s13 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s14 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s15 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s16 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s17 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s18 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s19 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s20 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s21 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s22 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s23 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s24 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s25 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h
  · exact rescue_optimized_bridge_s26 ⟨d,by simpa [rescueOptimizedCutoff] using hcut⟩ ⟨j,by omega⟩ h

end PoissonReserve.R020
