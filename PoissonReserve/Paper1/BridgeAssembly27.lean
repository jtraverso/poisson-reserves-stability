module

public import PoissonReserve.Paper1.BridgeAssembly

/-!
# P6 with the rows `(s, d) = (2, 7)` taken out of the bridge

The bridge decomposition (cost × auxiliary bound) is too weak at `(s, d, j) = (2, 7, 2)` for the
rescue law (`tools/prices/refute_bridge27.py`). Those rows are proved directly on the marked laws
(R025's exact two-block profile): `Rescue27`, `Redirection27`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

/-- The rescue bridge off the rows `(s, d) = (2, 7)`. -/
def BridgeRescue27.{u} (g : ℝ) : Prop :=
  ∀ (E B R : Type u) [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (d j : ℕ),
    Fintype.card B < 48 → 5 ≤ d → d % 2 = 1 → ¬(Fintype.card B = 2 ∧ d = 7) →
    7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → j + 2 * Fintype.card B ≤ d + 1 →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ U : ℝ, AuxiliaryBound net.toPhysicalIncidence (rescueRefinedTime d j t) j U ∧
      gateAwareCost d j t * U ≤ degreeProfile (g / Fintype.card B) j

/-- The redirection bridge off the rows `(s, d) = (2, 7)`. -/
def BridgeRedirection27.{u} (g : ℝ) : Prop :=
  ∀ (E B R : Type u) [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (d j : ℕ),
    Fintype.card B < 48 → 5 ≤ d → d % 2 = 1 → ¬(Fintype.card B = 2 ∧ d = 7) →
    7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → j + 2 * Fintype.card B ≤ d + 1 →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
    ∃ U : ℝ, 0 ≤ U ∧ AuxiliaryBound net.toPhysicalIncidence (h * repairEta d j) j U ∧
      gateAwareCost d j 0 * U ≤ degreeProfile (g / Fintype.card B) j

/-- The rescue reserve for two blocks and bank parameter seven (R025). -/
def Rescue27.{u} (g : ℝ) : Prop :=
  ∀ (E B R V : Type u) [Fintype E] [Fintype B] [Fintype R] [Fintype V]
    [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V),
    Fintype.card V = 7 + 1 → Fintype.card B = 2 →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      FactorialReserve (markedPathWeight net emb 7 t) (markedPathOutput net emb)
        (g / Fintype.card B) (2 * Fintype.card B)

/-- The redirection reserve for two blocks and bank parameter seven (R025). -/
def Redirection27.{u} (g : ℝ) : Prop :=
  ∀ (E B R V : Type u) [Fintype E] [Fintype B] [Fintype R] [Fintype V]
    [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V),
    Fintype.card V = 7 + 1 → Fintype.card B = 2 →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      FactorialReserve (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb)
        (g / Fintype.card B) (2 * Fintype.card B)

theorem rescue_bridge_range27.{u} {g : ℝ} (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2)
    (hob : BridgeRescue27.{u} g) (h27 : Rescue27.{u} g) : RescueReserve.{u} g {s | s < 48} := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs hI t ht ht1
  by_cases h27s : Fintype.card B = 2 ∧ d = 7
  · obtain ⟨hB, rfl⟩ := h27s
    exact h27 E B R V net emb hV hB t ht ht1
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
      obtain ⟨U, haux, hU⟩ := hob E B R net d j hs48 hd hodd h27s (by omega) hj2 hj hphys (by omega) t ht ht1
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


theorem redirection_bridge_range27.{u} {g : ℝ} (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2)
    (hob : BridgeRedirection27.{u} g) (h27 : Redirection27.{u} g) :
    RedirectionReserve.{u} g {s | s < 48} := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb d hV hd hodd hs hI h h0 h1
  by_cases h27s : Fintype.card B = 2 ∧ d = 7
  · obtain ⟨hB, rfl⟩ := h27s
    exact h27 E B R V net emb hV hB h h0 h1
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
      obtain ⟨U, hU0, haux, hU⟩ := hob E B R net d j hs48 hd hodd h27s (by omega) hj2 hj hphys hr h h0 h1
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

/-- **Paper 1 from the warm window, the punctured bridge and the rows `(2, 7)`.** -/
theorem paper1_of_warm_bridge27.{u} (hw : WarmObligation.{u} paper1Target)
    (hr : BridgeRescue27.{u} (1147 / 12500)) (hd : BridgeRedirection27.{u} (1147 / 12500))
    (h27r : Rescue27.{u} (1147 / 12500)) (h27d : Redirection27.{u} (1147 / 12500)) :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ :=
  paper1_of_warm_and_bridge hw (rescue_bridge_range27 (by norm_num) (by norm_num) hr h27r)
    (redirection_bridge_range27 (by norm_num) (by norm_num) hd h27d)

end PoissonReserve.Paper1
