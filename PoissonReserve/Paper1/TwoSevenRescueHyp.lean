module

public import PoissonReserve.Paper1.TwoSevenProfile
public import PoissonReserve.Paper1.TwoSevenRescueScalars
public import PoissonReserve.MarkedCoarseGateMajorant

/-!
# The rescue law at `(s, d) = (2, 7)`: bounds by support type

The coarse gate majorant bounds each inclusion mass by an exact gate average, evaluated in
`TwoSevenRescueExact`; `TwoSevenRescueScalars` bounds those polynomials.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem rs27_q2 : repairSurvival 7 2 = 13 / 15 := by
  norm_num [repairSurvival, repairHazard, rescueTransferA]
theorem rs27_a2 : repairHazard 7 2 = 2 / 15 := by
  norm_num [repairHazard, rescueTransferA]
theorem rs27_q3 : repairSurvival 7 3 = 7 / 8 := by
  norm_num [repairSurvival, repairHazard, rescueTransferA]
theorem rs27_a3 : repairHazard 7 3 = 1 / 8 := by
  norm_num [repairHazard, rescueTransferA]
theorem rs27_q4 : repairSurvival 7 4 = 15 / 17 := by
  norm_num [repairSurvival, repairHazard, rescueTransferA]
theorem rs27_a4 : repairHazard 7 4 = 2 / 17 := by
  norm_num [repairHazard, rescueTransferA]
theorem rs27_c2 : rescueCoarseTrigger 7 2 = 1 / 5 := by
  rw [rescueCoarseTrigger, min_eq_left (by norm_num)]; norm_num
theorem rs27_c3 : rescueCoarseTrigger 7 3 = 1 / 3 := by
  rw [rescueCoarseTrigger, min_eq_left (by norm_num)]; norm_num
theorem rs27_c4 : rescueCoarseTrigger 7 4 = 3 / 7 := by
  rw [rescueCoarseTrigger, min_eq_right (by norm_num)]
theorem rs27_r (t : ℝ) : rescuePrivateClock 7 t = 1 / 3 + 20 * t / 711 := by
  unfold rescuePrivateClock R016.gainFactor; ring
theorem rs27_p (t : ℝ) : rescuePathMarginal 7 t = 349 / 1680 + t / 252 := by
  unfold rescuePathMarginal R016.endpointMarginal; ring

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R] in
theorem two_block_pair (hB : Fintype.card B = 2) (b₀ b₁ : B) (hne : b₀ ≠ b₁) :
    (Finset.univ : Finset B) = {b₀, b₁} := by
  obtain ⟨c, hc, hU⟩ := two_block_other hB b₀
  have h1 : b₁ = b₀ ∨ b₁ = c := by simpa [hU] using Finset.mem_univ b₁
  rcases h1 with h1 | h1
  · exact (hne h1.symm).elim
  · rw [hU, h1]

section Law

variable (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
  (hV : Fintype.card V = 7 + 1) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
include hV ht ht1

theorem rescue27_major2 (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (hSj : S.card ≤ 2) :
    inclusionMass (markedPathWeight net emb 7 t) (markedPathOutput net emb) S ≤
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS) (13/15) (2/15)
        (t * (1/5)) (1/3 + 20 * t / 711) := by
  have h := markedInclusion_coarse_gate_majorant net emb S hS 7 2 hV (by norm_num) (by norm_num)
    le_rfl (by norm_num) hSj t ht ht1
  simp only [Nat.cast_ofNat] at h
  rw [rs27_q2, rs27_a2, rs27_c2, rs27_r] at h
  exact h

theorem rescue27_major3 (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (hSj : S.card ≤ 3) :
    inclusionMass (markedPathWeight net emb 7 t) (markedPathOutput net emb) S ≤
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS) (7/8) (1/8)
        (t * (1/3)) (1/3 + 20 * t / 711) := by
  have h := markedInclusion_coarse_gate_majorant net emb S hS 7 3 hV (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hSj t ht ht1
  simp only [Nat.cast_ofNat] at h
  rw [rs27_q3, rs27_a3, rs27_c3, rs27_r] at h
  exact h

theorem rescue27_major4 (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (hSj : S.card ≤ 4) :
    inclusionMass (markedPathWeight net emb 7 t) (markedPathOutput net emb) S ≤
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS) (15/17) (2/17)
        (t * (3/7)) (1/3 + 20 * t / 711) := by
  have h := markedInclusion_coarse_gate_majorant net emb S hS 7 4 hV (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hSj t ht ht1
  simp only [Nat.cast_ofNat] at h
  rw [rs27_q4, rs27_a4, rs27_c4, rs27_r] at h
  exact h

theorem rescue27_hyp (hB : Fintype.card B = 2) :
    TwoSevenHyp net.toPhysicalIncidence
      (inclusionMass (markedPathWeight net emb 7 t) (markedPathOutput net emb))
      (349 / 1680 + t / 252)
      (rescuePairSame true false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711))
      (rescuePairDiff true true (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711))
      (rescuePairDiff true false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711))
      (rescuePairDiff false false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711)) where
  p0 := by positivity
  same2 := by
    intro e f hef hS hs
    obtain ⟨b₁, hne, hU⟩ := two_block_other hB (net.source e)
    have h := rescue27_major2 net emb hV t ht ht1 {e, f} hS (Finset.card_le_two)
    rw [rescuePairSame_eq net.toPhysicalIncidence _ b₁ hne hU e f hef hS rfl hs.symm] at h
    exact h.trans (rescue27_PS_le _ _ t ht ht1)
  diff2 := by
    intro e f hef hS hs
    have hU := two_block_pair hB _ _ hs
    have h := rescue27_major2 net emb hV t ht ht1 {e, f} hS (Finset.card_le_two)
    rw [rescuePairDiff_eq net.toPhysicalIncidence _ _ hs hU e f hef hS rfl rfl] at h
    exact h.trans (rescue27_PD_le _ _ t ht ht1)
  diffP := by
    intro e f hef hS hs hre
    have hU := two_block_pair hB _ _ hs
    have h := rescue27_major2 net emb hV t ht ht1 {e, f} hS (Finset.card_le_two)
    rw [rescuePairDiff_eq net.toPhysicalIncidence _ _ hs hU e f hef hS rfl rfl] at h
    simp only [hre, Option.isNone_none] at h
    exact h.trans (rescue27_PD_mid _ t ht ht1)
  diffPP := by
    intro e f hef hS hs hre hrf
    have hU := two_block_pair hB _ _ hs
    have h := rescue27_major2 net emb hV t ht ht1 {e, f} hS (Finset.card_le_two)
    rw [rescuePairDiff_eq net.toPhysicalIncidence _ _ hs hU e f hef hS rfl rfl] at h
    simpa only [hre, hrf, Option.isNone_none] using h
  s0 := rescue27_s0 t ht ht1
  sBound := rescue27_sBound t ht ht1
  dBound := rescue27_dBound t ht ht1
  dpp0 := rescue27_dpp0 t ht ht1
  dss0 := rescue27_dss0 t ht ht1
  hY := rescue27_hY t ht ht1
  hA := lt_of_lt_of_le (by norm_num) (rescue27_hA t ht ht1)
  hAC := rescue27_hAC t ht ht1
  tri := by
    intro x y z hxy hxz hyz hS hs hs'
    have hU := two_block_pair hB _ _ (Ne.symm hs')
    have h := rescue27_major3 net emb hV t ht ht1 {x, y, z} hS (Finset.card_le_three)
    rw [rescueTriple_eq net.toPhysicalIncidence _ _ (Ne.symm hs') hU x y z hxy hxz hyz hS rfl
      hs.symm rfl] at h
    exact h.trans (rescue27_tri _ _ _ t ht ht1)
  tri1 := by
    intro x y z hxy hxz hyz hS hs hs' hrx hrz
    have hU := two_block_pair hB _ _ (Ne.symm hs')
    have h := rescue27_major3 net emb hV t ht ht1 {x, y, z} hS (Finset.card_le_three)
    rw [rescueTriple_eq net.toPhysicalIncidence _ _ (Ne.symm hs') hU x y z hxy hxz hyz hS rfl
      hs.symm rfl] at h
    simp only [hrx, hrz, Option.isNone_none] at h
    exact h.trans (rescue27_tri1 _ t ht ht1)
  tri2 := by
    intro x y z hxy hxz hyz hS hs hs' hrx
    have hU := two_block_pair hB _ _ (Ne.symm hs')
    have h := rescue27_major3 net emb hV t ht ht1 {x, y, z} hS (Finset.card_le_three)
    rw [rescueTriple_eq net.toPhysicalIncidence _ _ (Ne.symm hs') hU x y z hxy hxz hyz hS rfl
      hs.symm rfl] at h
    simp only [hrx, Option.isNone_none] at h
    exact h.trans (rescue27_tri2 _ _ t ht ht1)
  quad := by
    intro T hT h4
    obtain ⟨u, e, v, f, hue, huv, huf, hev, hef, hvf, rfl, hse, hsf, hsuv, hru, hrv⟩ :=
      four_layout net.toPhysicalIncidence hB T hT h4
    have hU := two_block_pair hB _ _ hsuv
    have h := rescue27_major4 net emb hV t ht ht1 {u, e, v, f} hT h4.le
    rw [rescueQuad_eq net.toPhysicalIncidence _ _ hsuv hU u e v f hue huv huf hev hef hvf hT rfl
      hse rfl hsf hru hrv] at h
    exact h.trans (rescue27_quad _ _ t ht ht1)

end Law

end PoissonReserve.Paper1
