module

public import PoissonReserve.Paper1.AtlasAssembly
public import PoissonReserve.Paper1.GateAwareTransfer
public import PoissonReserve.Paper1.WindowSplit

/-!
# P6: the range `s < 48` from one statement per network

The finite bridge reads, for each network, bank, degree and time, an auxiliary bound `U` and the
exact gate-aware bank price (`rescue_transfer_exact`, `redirection_transfer_exact`, valid from
`d ≥ 5`). `BridgeRescue g` and `BridgeRedirection g` are these per-network statements;
`rescue_bridge_range` and `redirection_bridge_range` turn them into both reserves for `s < 48`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

/-- Per-network statement of the bridge for the rescue law. -/
def BridgeRescue.{u} (g : ℝ) : Prop :=
  ∀ (E B R : Type u) [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (d j : ℕ),
    Fintype.card B < 48 → 5 ≤ d → d % 2 = 1 → 7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → j + 2 * Fintype.card B ≤ d + 1 →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ U : ℝ, AuxiliaryBound net.toPhysicalIncidence (rescueRefinedTime d j t) j U ∧
      gateAwareCost d j t * U ≤ degreeProfile (g / Fintype.card B) j

/-- Per-network statement of the bridge for the redirection law. -/
def BridgeRedirection.{u} (g : ℝ) : Prop :=
  ∀ (E B R : Type u) [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (d j : ℕ),
    Fintype.card B < 48 → 5 ≤ d → d % 2 = 1 → 7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → j + 2 * Fintype.card B ≤ d + 1 →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
    ∃ U : ℝ, 0 ≤ U ∧ AuxiliaryBound net.toPhysicalIncidence (h * repairEta d j) j U ∧
      gateAwareCost d j 0 * U ≤ degreeProfile (g / Fintype.card B) j

theorem rescue_bridge_range.{u} {g : ℝ} (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2)
    (hob : BridgeRescue.{u} g) : RescueReserve.{u} g {s | s < 48} := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs hI t ht ht1
  have hs48 : Fintype.card B < 48 := hI
  have hverts := embedded_vertex_count emb
  have hblocks := physical_block_vertex_count net emb
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hmarg : 0 ≤ rescuePathMarginal d t := by
    have hbase := R016.endpoint_uniform_lower d hdR
    have hi : 0 ≤ t / (36 * (d : ℝ)) := by positivity
    unfold rescuePathMarginal; linarith
  refine ⟨markedPathWeight_probability net emb d t hdR ht ht1, ?_, ?_⟩
  · intro w hw j hj
    have hI' : lawIntensity (markedPathWeight net emb d t) (markedPathOutput net emb) w =
        rescuePathMarginal d t * ∑ e, w e := by
      simp only [lawIntensity, markedPath_marginal_nat net emb d hV hd t, Finset.mul_sum]
    rw [hI']
    have hW : 0 ≤ rescuePathMarginal d t * ∑ e, w e :=
      mul_nonneg hmarg (Finset.sum_nonneg fun e _ => hw e)
    have hprof := profile_nonneg_of_le hg hg2 (Fintype.card B) j hs hj
    by_cases hj0 : j = 0
    · subst j
      rw [generatingPolynomial_coeff_zero _ _ (markedPathWeight_probability net emb d t hdR ht ht1)]
      simp [degreeProfile_zero]
    by_cases hj1 : j = 1
    · subst j
      rw [generatingPolynomial_coeff_one]
      simp_rw [markedPath_marginal_nat net emb d hV hd t]
      simp [degreeProfile_one, Finset.mul_sum]
    by_cases hr : j ≤ Fintype.card R
    · have hj2 : 2 ≤ j := by omega
      have hphys : 2 * j ≤ d + 1 := by omega
      obtain ⟨U, haux, hU⟩ := hob E B R net d j hs48 hd hodd (by omega) hj2 hj hphys (by omega) t ht ht1
      have h1 := rescue_transfer_exact net emb d j hV hd hodd hj2 hphys t ht ht1 w hw U
        (auxiliary_bound_all_weights _ _ j U haux w hw)
      have h2 : (rescuePathMarginal d t * ∑ e, w e) ^ j * gateAwareCost d j t * U ≤
          (rescuePathMarginal d t * ∑ e, w e) ^ j * degreeProfile (g / Fintype.card B) j := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU (pow_nonneg hW j)
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      rw [div_mul_eq_mul_div, le_div_iff₀ hf, mul_comm]
      exact h1.trans h2
    · rw [markedPath_coefficient_above_rank net emb d t w j (by omega)]
      exact mul_nonneg (div_nonneg (pow_nonneg hW j) (Nat.cast_nonneg _)) hprof
  · intro w j hj
    exact markedPath_coefficient_above_rank net emb d t w j (by omega)

theorem redirection_bridge_range.{u} {g : ℝ} (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2)
    (hob : BridgeRedirection.{u} g) : RedirectionReserve.{u} g {s | s < 48} := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs hI h h0 h1
  have hs48 : Fintype.card B < 48 := hI
  have hverts := embedded_vertex_count emb
  have hblocks := physical_block_vertex_count net emb
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hcast : (Fintype.card V : ℝ) - 1 = d := by rw [hV]; push_cast; ring
  have hmarg : 0 ≤ R016.redirectionMarginal d h := (repairMarginal_pos d h hdR h0).le
  refine ⟨markedRedirectionWeight_probability net emb h h0 h1, ?_, ?_⟩
  · intro w hw j hj
    have hI' : lawIntensity (markedRedirectionWeight net emb h)
        (markedRedirectionPathOutput net emb) w = R016.redirectionMarginal d h * ∑ e, w e := by
      simp only [lawIntensity, markedRedirection_marginal_exact net emb h, hcast, Finset.mul_sum]
    rw [hI']
    have hW : 0 ≤ R016.redirectionMarginal d h * ∑ e, w e :=
      mul_nonneg hmarg (Finset.sum_nonneg fun e _ => hw e)
    have hprof := profile_nonneg_of_le hg hg2 (Fintype.card B) j hs hj
    by_cases hj0 : j = 0
    · subst j
      rw [generatingPolynomial_coeff_zero _ _ (markedRedirectionWeight_probability net emb h h0 h1)]
      simp [degreeProfile_zero]
    by_cases hj1 : j = 1
    · subst j
      rw [generatingPolynomial_coeff_one]
      simp_rw [markedRedirection_marginal_exact net emb h, hcast]
      simp [degreeProfile_one, Finset.mul_sum]
    by_cases hr : j + 2 * Fintype.card B ≤ d + 1
    · have hj2 : 2 ≤ j := by omega
      have hphys : 2 * j ≤ d + 1 := by omega
      obtain ⟨U, hU0, haux, hU⟩ := hob E B R net d j hs48 hd hodd (by omega) hj2 hj hphys hr h h0 h1
      have hb := auxiliary_bound_all_weights _ _ j U haux w hw
      have h1' := redirection_transfer_exact net emb d j hV hd hodd hj2 hphys h h0 h1 w hw U hU0
        (by rw [mul_comm (repairEta (d:ℝ) (j:ℝ)) h]; exact hb)
      have h2 : (R016.redirectionMarginal d h * ∑ e, w e) ^ j * gateAwareCost d j 0 * U ≤
          (R016.redirectionMarginal d h * ∑ e, w e) ^ j * degreeProfile (g / Fintype.card B) j := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU (pow_nonneg hW j)
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      rw [div_mul_eq_mul_div, le_div_iff₀ hf, mul_comm]
      exact h1'.trans h2
    · rw [markedRedirection_coefficient_above_rank net emb d j hV (by omega) h w]
      exact mul_nonneg (div_nonneg (pow_nonneg hW j) (Nat.cast_nonneg _)) hprof
  · intro w j hj
    exact markedRedirection_coefficient_above_rank net emb d j hV (by omega) h w

/-- **Paper 1 from the warm window and the two per-network bridge statements.** -/
theorem paper1_of_warm_and_bridge_obligations.{u} (hw : WarmObligation.{u} paper1Target)
    (hr : BridgeRescue.{u} (1147 / 12500)) (hd : BridgeRedirection.{u} (1147 / 12500)) :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ :=
  paper1_of_warm_and_bridge hw (rescue_bridge_range (by norm_num) (by norm_num) hr)
    (redirection_bridge_range (by norm_num) (by norm_num) hd)

end PoissonReserve.Paper1
