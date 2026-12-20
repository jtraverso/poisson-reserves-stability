module

public import PoissonReserve.Paper1.Marked
public import PoissonReserve.Paper1.SupportReduction
public import PoissonReserve.RepairTimeBounds

/-!
# P7: the range `s ≥ 48` from one statement per network

`AtlasObligation g` is what the atlas (P3–P5) must prove: for every network with `s ≥ 48`
blocks, every bank `d ≥ 13` with `7 s ≤ 2 d + 2`, every degree `2 ≤ j ≤ 2 s` and every
auxiliary time `u ∈ [0, 1]`, an auxiliary bound `U` whose bank-charged value is below `C_j(g/s)`.
`rescue_atlas_range` and `redirection_atlas_range` turn it into both reserves for `s ≥ 48`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

def AtlasObligation.{u} (g : ℝ) : Prop :=
  ∀ (E B R : Type u) [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (d j : ℕ),
    48 ≤ Fintype.card B → 13 ≤ d → 7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    ∃ U : ℝ, 0 ≤ U ∧ AuxiliaryBound net.toPhysicalIncidence u j U ∧
      ((1 - bankLoss d j) ^ j)⁻¹ * U ≤ degreeProfile (g / Fintype.card B) j

theorem profile_nonneg_of_le {g : ℝ} (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2) (s j : ℕ) (hs : 1 ≤ s)
    (hj : j ≤ 2 * s) : 0 ≤ degreeProfile (g / s) j := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  apply degreeProfile_nonneg _ _ (by positivity)
  have hjR : (j : ℝ) ≤ 2 * s := by exact_mod_cast hj
  rw [mul_div_assoc', div_le_one hs0]
  nlinarith

theorem rescue_atlas_range.{u} {g : ℝ} (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2)
    (hob : AtlasObligation.{u} g) : RescueReserve.{u} g {s | 48 ≤ s} := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs hI t ht ht1
  have hs48 : 48 ≤ Fintype.card B := hI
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
      have hd13 : 13 ≤ d := by omega
      have hu := (auxiliary_times d j t hdR (by exact_mod_cast hj2) ht ht1).1
      have hη := (auxiliary_times d j t hdR (by exact_mod_cast hj2) ht ht1).2.2
      obtain ⟨U, hU0, haux, hU⟩ := hob E B R net d j hs48 hd13 (by omega) hj2 hj hphys
        (rescueRefinedTime d j t) hu.1 (hu.2.trans hη)
      have h1 := rescue_from_auxiliary net emb d j hV hd13 hodd hj2 hphys t ht ht1 w hw U hU0 haux
      have h2 : (rescuePathMarginal d t * ∑ e, w e) ^ j * ((1 - bankLoss d j) ^ j)⁻¹ * U ≤
          (rescuePathMarginal d t * ∑ e, w e) ^ j * degreeProfile (g / Fintype.card B) j := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU (pow_nonneg hW j)
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      rw [div_mul_eq_mul_div, le_div_iff₀ hf, mul_comm]
      exact h1.trans h2
    · rw [markedPath_coefficient_above_rank net emb d t w j (by omega)]
      exact mul_nonneg (div_nonneg (pow_nonneg hW j) (Nat.cast_nonneg _)) hprof
  · intro w j hj
    exact markedPath_coefficient_above_rank net emb d t w j (by omega)

theorem redirection_atlas_range.{u} {g : ℝ} (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2)
    (hob : AtlasObligation.{u} g) : RedirectionReserve.{u} g {s | 48 ≤ s} := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs hI h h0 h1
  have hs48 : 48 ≤ Fintype.card B := hI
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
      have hd13 : 13 ≤ d := by omega
      have ht := (auxiliary_times d j h hdR (by exact_mod_cast hj2) h0 h1).2
      obtain ⟨U, hU0, haux, hU⟩ := hob E B R net d j hs48 hd13 (by omega) hj2 hj hphys
        (h * repairEta d j) ht.1.1 (ht.1.2.trans ht.2)
      have h1' := redirection_from_auxiliary net emb d j hV hd13 hodd hj2 hphys h h0 h1 w hw U hU0
        haux
      have h2 : (R016.redirectionMarginal d h * ∑ e, w e) ^ j * ((1 - bankLoss d j) ^ j)⁻¹ * U ≤
          (R016.redirectionMarginal d h * ∑ e, w e) ^ j * degreeProfile (g / Fintype.card B) j := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU (pow_nonneg hW j)
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      rw [div_mul_eq_mul_div, le_div_iff₀ hf, mul_comm]
      exact h1'.trans h2
    · rw [markedRedirection_coefficient_above_rank net emb d j hV (by omega) h w]
      exact mul_nonneg (div_nonneg (pow_nonneg hW j) (Nat.cast_nonneg _)) hprof
  · intro w j hj
    exact markedRedirection_coefficient_above_rank net emb d j hV (by omega) h w

/-- **Paper 1 from the two open statements**: the atlas obligation at `18351/200000` and the
finite bridge at `1147/12500`. -/
theorem paper1_of_atlas_and_bridge.{u} (hob : AtlasObligation.{u} paper1Target)
    (hbr : RescueReserve.{u} (1147 / 12500) {s | s < 48})
    (hbd : RedirectionReserve.{u} (1147 / 12500) {s | s < 48}) :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ :=
  ⟨rescue_target_of_ranges (rescue_atlas_range (by unfold paper1Target; norm_num)
      (by unfold paper1Target; norm_num) hob) hbr,
    redirection_target_of_ranges (redirection_atlas_range (by unfold paper1Target; norm_num)
      (by unfold paper1Target; norm_num) hob) hbd⟩

end PoissonReserve.Paper1
