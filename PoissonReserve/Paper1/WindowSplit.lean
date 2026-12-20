module

public import PoissonReserve.Paper1.ColdWindow

/-!
# The two time windows

`WarmObligation g` is `NetObligation g` restricted to auxiliary times `49/50 ≤ u ≤ 1`, where the
sibling reserve of R038 holds. The cold window `u ≤ 49/50` is `cold_window`. Hence Paper 1
reduces to the warm window of the atlas and the finite bridge.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open R019

def WarmObligation.{u} (g : ℝ) : Prop :=
  ∀ (E B : Type u) [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
    (net : RedirectionIncidence E B) (d j : ℕ),
    48 ≤ Fintype.card B → 13 ≤ d → 7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → ∀ u : ℝ, 49 / 50 ≤ u → u ≤ 1 →
      ∃ (P : Finset E) (K β α : ℕ → ℝ),
        (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧ β (j - 1) = 0 ∧ α (j - 1) = 0 ∧
        (∀ A : Finset E, A.card + 2 ≤ j →
          CreditStateC (topologyArray net (blockMu false net) u) P K β α j A) ∧
        ((1 - bankLoss d j) ^ j)⁻¹ * (uniformProduct K j 0 * Real.exp (-α 0)) ≤
          degreeProfile (g / Fintype.card B) j

theorem net_of_warm.{u} (h : WarmObligation.{u} paper1Target) : NetObligation.{u} paper1Target := by
  intro E B _ _ _ _ net d j hs hd hds hj hjs hjd u hu0 hu1
  rcases le_or_gt u (49 / 50) with hu | hu
  · exact cold_window net d j hs hds hj hjs u hu0 hu
  · exact h E B net d j hs hd hds hj hjs hjd u hu.le hu1

/-- **Paper 1 from the warm window and the finite bridge.** -/
theorem paper1_of_warm_and_bridge.{u} (hw : WarmObligation.{u} paper1Target)
    (hbr : RescueReserve.{u} (1147 / 12500) {s | s < 48})
    (hbd : RedirectionReserve.{u} (1147 / 12500) {s | s < 48}) :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ :=
  paper1_of_atlas_and_bridge
    (atlas_of_support (by unfold paper1Target; norm_num) (by unfold paper1Target; norm_num)
      (support_of_net (net_of_warm hw))) hbr hbd

end PoissonReserve.Paper1
