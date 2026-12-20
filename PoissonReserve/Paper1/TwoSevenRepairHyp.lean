module

public import PoissonReserve.Paper1.TwoSevenRescueHyp
public import PoissonReserve.Paper1.TwoSevenRepairScalars
public import PoissonReserve.MarkedRepairComparison

/-!
# The redirection law at `(s, d) = (2, 7)`: bounds by support type

The repair gate majorant bounds each inclusion mass by an exact gate average, evaluated in
`TwoSevenRepairExact`; `TwoSevenRepairScalars` bounds those polynomials.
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

theorem rd27_p (h : ℝ) : R016.redirectionMarginal 7 h = 9 / 56 + 79 * h / 1680 := by
  unfold R016.redirectionMarginal R016.gainFactor; ring

section Law

variable (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
  (hV : Fintype.card V = 7 + 1) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
include hV h0 h1

theorem repair27_major2 (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (hSj : S.card ≤ 2) :
    inclusionMass (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) S ≤
      repairGateAverage (restrictIncidence net.toPhysicalIncidence S hS) (13/15) (2/15) h := by
  have hh := markedRedirectionInclusion_gate_majorant net emb S hS 7 2 hV (by norm_num)
    (by norm_num) le_rfl (by norm_num) hSj h h0
  simp only [Nat.cast_ofNat] at hh
  rw [rs27_q2, rs27_a2] at hh
  exact hh

theorem repair27_major3 (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (hSj : S.card ≤ 3) :
    inclusionMass (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) S ≤
      repairGateAverage (restrictIncidence net.toPhysicalIncidence S hS) (7/8) (1/8) h := by
  have hh := markedRedirectionInclusion_gate_majorant net emb S hS 7 3 hV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hSj h h0
  simp only [Nat.cast_ofNat] at hh
  rw [rs27_q3, rs27_a3] at hh
  exact hh

theorem repair27_major4 (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S) (hSj : S.card ≤ 4) :
    inclusionMass (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) S ≤
      repairGateAverage (restrictIncidence net.toPhysicalIncidence S hS) (15/17) (2/17) h := by
  have hh := markedRedirectionInclusion_gate_majorant net emb S hS 7 4 hV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hSj h h0
  simp only [Nat.cast_ofNat] at hh
  rw [rs27_q4, rs27_a4] at hh
  exact hh

theorem repair27_hyp (hB : Fintype.card B = 2) :
    TwoSevenHyp net.toPhysicalIncidence
      (inclusionMass (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb))
      (9/56 + 79*h/1680)
      (repairPairSame true false (13/15) (2/15) h)
      (repairPairDiff true true (13/15) (2/15) h)
      (repairPairDiff true false (13/15) (2/15) h)
      (repairPairDiff false false (13/15) (2/15) h) where
  p0 := by positivity
  same2 := by
    intro e f hef hS hs
    obtain ⟨b₁, hne, hU⟩ := two_block_other hB (net.source e)
    have hh := repair27_major2 net emb hV h h0 h1 {e, f} hS (Finset.card_le_two)
    rw [repairPairSame_eq net.toPhysicalIncidence _ b₁ hne hU e f hef hS rfl hs.symm] at hh
    exact hh.trans (repair27_PS_le _ _ h h0 h1)
  diff2 := by
    intro e f hef hS hs
    have hU := two_block_pair hB _ _ hs
    have hh := repair27_major2 net emb hV h h0 h1 {e, f} hS (Finset.card_le_two)
    rw [repairPairDiff_eq net.toPhysicalIncidence _ _ hs hU e f hef hS rfl rfl] at hh
    exact hh.trans (repair27_PD_le _ _ h h0 h1)
  diffP := by
    intro e f hef hS hs hre
    have hU := two_block_pair hB _ _ hs
    have hh := repair27_major2 net emb hV h h0 h1 {e, f} hS (Finset.card_le_two)
    rw [repairPairDiff_eq net.toPhysicalIncidence _ _ hs hU e f hef hS rfl rfl] at hh
    simp only [hre, Option.isNone_none] at hh
    exact hh.trans (repair27_PD_mid _ h h0 h1)
  diffPP := by
    intro e f hef hS hs hre hrf
    have hU := two_block_pair hB _ _ hs
    have hh := repair27_major2 net emb hV h h0 h1 {e, f} hS (Finset.card_le_two)
    rw [repairPairDiff_eq net.toPhysicalIncidence _ _ hs hU e f hef hS rfl rfl] at hh
    simpa only [hre, hrf, Option.isNone_none] using hh
  s0 := repair27_s0 h h0 h1
  sBound := repair27_sBound h h0 h1
  dBound := repair27_dBound h h0 h1
  dpp0 := repair27_dpp0 h h0 h1
  dss0 := repair27_dss0 h h0 h1
  hY := repair27_hY h h0 h1
  hA := lt_of_lt_of_le (by norm_num) (repair27_hA h h0 h1)
  hAC := repair27_hAC h h0 h1
  tri := by
    intro x y z hxy hxz hyz hS hs hs'
    have hU := two_block_pair hB _ _ (Ne.symm hs')
    have hh := repair27_major3 net emb hV h h0 h1 {x, y, z} hS (Finset.card_le_three)
    rw [repairTriple_eq net.toPhysicalIncidence _ _ (Ne.symm hs') hU x y z hxy hxz hyz hS rfl
      hs.symm rfl] at hh
    exact hh.trans (repair27_tri _ _ _ h h0 h1)
  tri1 := by
    intro x y z hxy hxz hyz hS hs hs' hrx hrz
    have hU := two_block_pair hB _ _ (Ne.symm hs')
    have hh := repair27_major3 net emb hV h h0 h1 {x, y, z} hS (Finset.card_le_three)
    rw [repairTriple_eq net.toPhysicalIncidence _ _ (Ne.symm hs') hU x y z hxy hxz hyz hS rfl
      hs.symm rfl] at hh
    simp only [hrx, hrz, Option.isNone_none] at hh
    exact hh.trans (repair27_tri1 _ h h0 h1)
  tri2 := by
    intro x y z hxy hxz hyz hS hs hs' hrx
    have hU := two_block_pair hB _ _ (Ne.symm hs')
    have hh := repair27_major3 net emb hV h h0 h1 {x, y, z} hS (Finset.card_le_three)
    rw [repairTriple_eq net.toPhysicalIncidence _ _ (Ne.symm hs') hU x y z hxy hxz hyz hS rfl
      hs.symm rfl] at hh
    simp only [hrx, Option.isNone_none] at hh
    exact hh.trans (repair27_tri2 _ _ h h0 h1)
  quad := by
    intro T hT h4
    obtain ⟨u, e, v, f, hue, huv, huf, hev, hef, hvf, rfl, hse, hsf, hsuv, hru, hrv⟩ :=
      four_layout net.toPhysicalIncidence hB T hT h4
    have hU := two_block_pair hB _ _ hsuv
    have hh := repair27_major4 net emb hV h h0 h1 {u, e, v, f} hT h4.le
    rw [repairQuad_eq net.toPhysicalIncidence _ _ hsuv hU u e v f hue huv huf hev hef hvf hT rfl
      hse rfl hsf hru hrv] at hh
    exact hh.trans (repair27_quad _ _ h h0 h1)

end Law

end PoissonReserve.Paper1
