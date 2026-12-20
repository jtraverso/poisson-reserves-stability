module

public import PoissonReserve.Paper1.AtlasAssembly
public import PoissonReserve.Paper1.AuxiliaryContraction
public import PoissonReserve.Paper1.AdaptiveCredit
public import PoissonReserve.Paper1.ReaderBank
public import PoissonReserve.Paper1.TopologyTensor

/-!
# P3–P7: the atlas obligation from one credit contraction per support

`SupportObligation g` asks, on each compatible support `S` of a network with `s ≥ 48` blocks,
for a majorant `q` of the auxiliary array, private set `P`, capacities `K`, credits `β`, `α`
with curved credit states at every depth, and the reader's scalar inequality
`((1 - A_d)^j)⁻¹ · Π_j(K) e^{-α₀} ≤ C_j(g/s)`. `atlas_of_support` gives `AtlasObligation g`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

def SupportObligation.{u} (g : ℝ) : Prop :=
  ∀ (E B R : Type u) [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (d j : ℕ),
    48 ≤ Fintype.card B → 13 ≤ d → 7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S),
      ∃ (q : Finset S → ℝ) (P : Finset S) (K β α : ℕ → ℝ),
        Majorant (redirectionInclusion (restrictIncidence net.toPhysicalIncidence S hS) u) q ∧
        (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧ β (j - 1) = 0 ∧ α (j - 1) = 0 ∧
        (∀ A : Finset S, A.card + 2 ≤ j → CreditStateC q P K β α j A) ∧
        ((1 - bankLoss d j) ^ j)⁻¹ * (uniformProduct K j 0 * Real.exp (-α 0)) ≤
          degreeProfile (g / Fintype.card B) j

/-- The bank charge of the atlas range is below one. -/
theorem bankLoss_lt_one (s d j : ℕ) (hs : 48 ≤ s) (hd : 7 * s ≤ 2 * d + 2) (hj : 1 ≤ j)
    (hjs : j ≤ 2 * s) : bankLoss d j < 1 := by
  have hsR : (48 : ℝ) ≤ s := by exact_mod_cast hs
  have hdR : 7 * (s : ℝ) ≤ 2 * d + 2 := by exact_mod_cast hd
  have hb := bankLoss_reader 48 s d j (by norm_num) hsR hdR hj
  simp only at hb
  have hs0 : (0 : ℝ) < s := by linarith
  have ht : ((j : ℝ) - 1) / s ≤ 2 := by
    rw [div_le_iff₀ hs0]
    have : (j : ℝ) ≤ 2 * s := by exact_mod_cast hjs
    linarith
  have ht0 : 0 ≤ ((j : ℝ) - 1) / s := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact div_nonneg (by linarith) hs0.le
  have hx : (1 / (s : ℝ)) ^ 2 ≤ 1 / 48 ^ 2 := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hsR 2)
  have hc : (0 : ℝ) ≤ (115 / 72) / ((7 * 48 - 2) / (2 * 48)) ^ 3 := by norm_num
  have hbig : (197 / 528) / ((7 * 48 - 2) / (2 * 48) : ℝ) ^ 2 +
      (10 / 9) / (48 * ((7 * 48 - 2) / (2 * 48)) ^ 3) +
      (115 / 72) / ((7 * 48 - 2) / (2 * 48)) ^ 3 * (((j : ℝ) - 1) / s) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ht hc
    norm_num at this ⊢
    linarith
  have hpos : (0 : ℝ) ≤ (197 / 528) / ((7 * 48 - 2) / (2 * 48) : ℝ) ^ 2 +
      (10 / 9) / (48 * ((7 * 48 - 2) / (2 * 48)) ^ 3) +
      (115 / 72) / ((7 * 48 - 2) / (2 * 48)) ^ 3 * (((j : ℝ) - 1) / s) := by positivity
  calc bankLoss d j ≤ _ := hb
    _ ≤ 1 / 48 ^ 2 * 1 := mul_le_mul hx hbig hpos (by norm_num)
    _ < 1 := by norm_num

theorem atlas_of_support.{u} {g : ℝ} (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2)
    (h : SupportObligation.{u} g) : AtlasObligation.{u} g := by
  intro E B R _ _ _ _ _ _ net d j hs hd hds hj hjs hjd u hu0 hu1
  have hbl := bankLoss_lt_one (Fintype.card B) d j hs hds (by omega) hjs
  have hpos : 0 < (1 - bankLoss d j) ^ j := pow_pos (by linarith) j
  have hprof := profile_nonneg_of_le hg hg2 (Fintype.card B) j (by omega) hjs
  refine ⟨(1 - bankLoss d j) ^ j * degreeProfile (g / Fintype.card B) j,
    mul_nonneg hpos.le hprof, ?_, ?_⟩
  · apply auxiliary_of_creditsC net.toPhysicalIncidence u hu0 j (by omega)
    intro S hS
    obtain ⟨q, P, K, β, α, hq, hK, hβ, hα, hst, hU⟩ :=
      h E B R net d j hs hd hds hj hjs hjd u hu0 hu1 S hS
    refine ⟨q, P, K, β, α, hq, hK, hβ, hα, hst, ?_⟩
    rw [inv_mul_le_iff₀ hpos] at hU
    exact hU
  · rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- The obligation on one redirection network with `s` blocks (supports are such networks). -/
def NetObligation.{u} (g : ℝ) : Prop :=
  ∀ (E B : Type u) [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
    (net : RedirectionIncidence E B) (d j : ℕ),
    48 ≤ Fintype.card B → 13 ≤ d → 7 * Fintype.card B ≤ 2 * d + 2 → 2 ≤ j →
    j ≤ 2 * Fintype.card B → 2 * j ≤ d + 1 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∃ (P : Finset E) (K β α : ℕ → ℝ),
        (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧ β (j - 1) = 0 ∧ α (j - 1) = 0 ∧
        (∀ A : Finset E, A.card + 2 ≤ j →
          CreditStateC (topologyArray net (blockMu false net) u) P K β α j A) ∧
        ((1 - bankLoss d j) ^ j)⁻¹ * (uniformProduct K j 0 * Real.exp (-α 0)) ≤
          degreeProfile (g / Fintype.card B) j

theorem support_of_net.{u} {g : ℝ} (h : NetObligation.{u} g) : SupportObligation.{u} g := by
  intro E B R _ _ _ _ _ _ net d j hs hd hds hj hjs hjd u hu0 hu1 S hS
  obtain ⟨P, K, β, α, hK, hβ, hα, hst, hU⟩ :=
    h S B (restrictIncidence net.toPhysicalIncidence S hS) d j hs hd hds hj hjs hjd u hu0 hu1
  exact ⟨_, P, K, β, α, selective_majorant _ u hu0 hu1, hK, hβ, hα, hst, hU⟩

end PoissonReserve.Paper1
