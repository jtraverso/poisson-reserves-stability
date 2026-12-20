module

public import PoissonReserve.Paper1.LocalToGlobal
public import PoissonReserve.Paper1.TopologyTensor

/-!
# P3: local excesses of the topology tensor

All of them are rational in `x = h/(3+h) ∈ [0,1/4]`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

/-- Local factor of the topology tensor. -/
def topoFactor (μ h : ℝ) (k l : ℕ) : ℝ := normalizedBlockFactor k l h * topologyGain μ h k l

def timeX (h : ℝ) : ℝ := h / (3 + h)

theorem timeX_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : 0 ≤ timeX h ∧ timeX h ≤ 1/4 := by
  unfold timeX
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]; linarith

theorem timeX_mono {h h' : ℝ} (h0 : 0 ≤ h) (hh : h ≤ h') : timeX h ≤ timeX h' := by
  unfold timeX
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

section values
variable (μ h : ℝ)

theorem topoFactor_00 : topoFactor μ h 0 0 = 1 := by
  simp [topoFactor, topologyGain, normalizedBlockFactor, blockFactor]
theorem topoFactor_10 : topoFactor μ h 1 0 = 1 := by
  simp [topoFactor, topologyGain, normalizedBlockFactor, blockFactor, Nat.descFactorial]
theorem topoFactor_20 : topoFactor μ h 2 0 = 3/2 := by
  simp [topoFactor, topologyGain, normalizedBlockFactor, blockFactor, Nat.descFactorial]
  norm_num

variable (h0 : 0 ≤ h)
include h0

theorem topoFactor_01 : topoFactor μ h 0 1 = 1 := by
  have : (3 + h) ≠ 0 := by positivity
  have h2 : (1 + h/3) ≠ 0 := by positivity
  have e : topoFactor μ h 0 1 = (1 + h/3) / (1 + h/3) := by
    simp [topoFactor, topologyGain, normalizedBlockFactor, blockFactor]
  rw [e, div_self h2]
theorem topoFactor_11 : topoFactor μ h 1 1 = 1 + μ * timeX h := modified_factor_one_one μ h h0
theorem topoFactor_21 : topoFactor μ h 2 1 = 3/2 * (1 + 2 * timeX h) := by
  have : (3 + h) ≠ 0 := by positivity
  have h2 : (1 + h/3) ≠ 0 := by positivity
  simp [topoFactor, topologyGain, normalizedBlockFactor, blockFactor, Nat.descFactorial, timeX]
  field_simp
  ring
theorem topoFactor_02 : topoFactor μ h 0 2 = (1 + timeX h) * (1 - timeX h) := by
  have : (3 + h) ≠ 0 := by positivity
  have h2 : (1 + h/3) ≠ 0 := by positivity
  simp [topoFactor, topologyGain, normalizedBlockFactor, blockFactor, timeX]
  field_simp
  ring
theorem topoFactor_12 : topoFactor μ h 1 2 = (1 + 2 * timeX h) * (1 - timeX h) := by
  have : (3 + h) ≠ 0 := by positivity
  have h2 : (1 + h/3) ≠ 0 := by positivity
  simp [topoFactor, topologyGain, normalizedBlockFactor, blockFactor, Nat.descFactorial, timeX]
  field_simp
  ring
theorem topoFactor_03 : topoFactor μ h 0 3 = (1 + 2 * timeX h) * (1 - timeX h) ^ 2 := by
  have : (3 + h) ≠ 0 := by positivity
  have h2 : (1 + h/3) ≠ 0 := by positivity
  simp [topoFactor, topologyGain, normalizedBlockFactor, blockFactor, timeX]
  field_simp
  ring

end values

section excesses
variable (μ h : ℝ)

theorem excOO_00 : excOO (topoFactor μ h) 0 0 = 1/2 := by
  simp only [excOO, zero_add, topoFactor_00, topoFactor_10, topoFactor_20]; norm_num

variable (h0 : 0 ≤ h)
include h0

theorem excOO_01 : excOO (topoFactor μ h) 0 1 =
    3/2 * (1 + 2 * timeX h) / (1 + μ * timeX h) ^ 2 - 1 := by
  simp only [excOO, zero_add, topoFactor_01 μ h h0, topoFactor_11 μ h h0, topoFactor_21 μ h h0]
  rw [mul_one, sq]
theorem excOI_00 : excOI (topoFactor μ h) 0 0 = μ * timeX h := by
  simp only [excOI, zero_add, topoFactor_00, topoFactor_10, topoFactor_01 μ h h0,
    topoFactor_11 μ h h0]; ring
theorem excOI_10 : excOI (topoFactor μ h) 1 0 = (1 + 2 * timeX h) / (1 + μ * timeX h) - 1 := by
  simp only [excOI, zero_add, Nat.reduceAdd, topoFactor_20, topoFactor_10, topoFactor_21 μ h h0,
    topoFactor_11 μ h h0]
  congr 1
  rw [mul_one, mul_div_mul_left _ _ (by norm_num : (3/2 : ℝ) ≠ 0)]
theorem excOI_01 (hμ : 0 ≤ μ) (h1 : h ≤ 1) : excOI (topoFactor μ h) 0 1 =
    (1 + 2 * timeX h) / ((1 + μ * timeX h) * (1 + timeX h)) - 1 := by
  simp only [excOI, zero_add, Nat.reduceAdd, topoFactor_01 μ h h0, topoFactor_12 μ h h0,
    topoFactor_11 μ h h0, topoFactor_02 μ h h0]
  obtain ⟨a, b⟩ := timeX_bounds h h0 h1
  have e1 : 1 - timeX h ≠ 0 := by linarith
  have e2 : 1 + timeX h ≠ 0 := by positivity
  have e3 : 1 + μ * timeX h ≠ 0 := by positivity
  field_simp
theorem defII_00 : defII (topoFactor μ h) 0 0 = timeX h ^ 2 := by
  simp only [defII, zero_add, topoFactor_00, topoFactor_01 μ h h0, topoFactor_02 μ h h0]; ring
theorem defII_10 : defII (topoFactor μ h) 1 0 =
    1 - (1 + 2 * timeX h) * (1 - timeX h) / (1 + μ * timeX h) ^ 2 := by
  simp only [defII, zero_add, topoFactor_10, topoFactor_11 μ h h0, topoFactor_12 μ h h0]
  rw [mul_one, sq]
theorem defII_01 (h1 : h ≤ 1) : defII (topoFactor μ h) 0 1 = timeX h ^ 2 / (1 + timeX h) ^ 2 := by
  simp only [defII, zero_add, Nat.reduceAdd, topoFactor_01 μ h h0, topoFactor_03 μ h h0,
    topoFactor_02 μ h h0]
  obtain ⟨a, b⟩ := timeX_bounds h h0 h1
  have e1 : 1 - timeX h ≠ 0 := by linarith
  have e2 : 1 + timeX h ≠ 0 := by positivity
  field_simp
  ring

end excesses

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem topologyArray_eq_blockArray (net : RedirectionIncidence E B) (μ : B → ℝ) (h : ℝ)
    (h0 : 0 ≤ h) : topologyArray net μ h =
      blockArray net ((3+h)/18) fun b => topoFactor (μ b) h := by
  funext A; exact topologyArray_factorization net μ h h0 A

omit [Fintype B] in
theorem topo_positiveFactors (net : RedirectionIncidence E B) (μ : B → ℝ) (hμ : ∀ b, 1/2 ≤ μ b)
    (h : ℝ) (h0 : 0 ≤ h) : PositiveFactors net fun b => topoFactor (μ b) h := by
  intro A b
  refine mul_pos ?_ (lt_of_lt_of_le one_pos (topologyGain_ge_one _ h (hμ b) h0 _ _))
  exact div_pos (mul_pos (blockInclusionFactor_positive net h h0 A b) (by positivity))
    (by positivity)

omit [Fintype B] in
/-- Output-output excesses and input-input deficits are nonnegative wherever they occur. -/
theorem topo_signedFactors (net : RedirectionIncidence E B) (μ : B → ℝ) (hμ : ∀ b, 1/2 ≤ μ b)
    (hμ1 : ∀ b, μ b ≤ 1) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (A : Finset E) :
    SignedFactors net (fun b => topoFactor (μ b) h) A where
  oo b := by
    by_cases hex : ∃ e, e ∉ A ∧ ∃ f, f ∉ A ∧ e ≠ f ∧ net.source e = b ∧ net.source f = b
    · left
      obtain ⟨e, he, f, hf, hef, h2, h3⟩ := hex
      have hc := local_pair_capacities net A e f he hf hef b
      simp only [h2, h3, ite_true] at hc
      obtain ⟨x0, x1⟩ := timeX_bounds h h0 h1
      have hk : pinOut net A b = 0 := by unfold pinOut; omega
      have hl : pinIn net A b = 0 ∨ pinIn net A b = 1 := by unfold pinIn; omega
      rcases hl with hl | hl
      · rw [hk, hl, excOO_00]; norm_num
      · rw [hk, hl, excOO_01 _ _ h0]
        have a := hμ b
        have a' := hμ1 b
        have : 0 < (1 + μ b * timeX h) ^ 2 := by positivity
        rw [sub_nonneg, one_le_div this]
        nlinarith [mul_nonneg x0 (sub_nonneg.2 a'), mul_nonneg x0 x0,
          mul_nonneg (mul_nonneg x0 x0) (sub_nonneg.2 a'), mul_nonneg (by linarith : 0 ≤ μ b) x0]
    · right
      intro e he f hf hef hh
      exact hex ⟨e, he, f, hf, hef, hh⟩
  ii b := by
    by_cases hex : ∃ e, e ∉ A ∧ ∃ f, f ∉ A ∧ e ≠ f ∧ net.requester e = some b ∧
        net.requester f = some b
    · left
      obtain ⟨e, he, f, hf, hef, h2, h3⟩ := hex
      have hc := local_pair_capacities net A e f he hf hef b
      simp only [h2, h3, ite_true] at hc
      obtain ⟨x0, x1⟩ := timeX_bounds h h0 h1
      have hkl : pinOut net A b + pinIn net A b ≤ 1 := by unfold pinOut pinIn; omega
      have hcase : (pinOut net A b = 0 ∧ pinIn net A b = 0) ∨
          (pinOut net A b = 1 ∧ pinIn net A b = 0) ∨ (pinOut net A b = 0 ∧ pinIn net A b = 1) := by
        omega
      rcases hcase with ⟨hk, hl⟩ | ⟨hk, hl⟩ | ⟨hk, hl⟩
      · rw [hk, hl, defII_00 _ _ h0]; positivity
      · rw [hk, hl, defII_10 _ _ h0]
        have a := hμ b
        have : 0 < (1 + μ b * timeX h) ^ 2 := by positivity
        rw [sub_nonneg, div_le_one this]
        nlinarith [mul_nonneg x0 (sub_nonneg.2 a), mul_nonneg x0 x0, sq_nonneg (μ b * timeX h)]
      · rw [hk, hl, defII_01 _ _ h0 h1]; positivity
    · right
      intro e he f hf hef hh
      exact hex ⟨e, he, f, hf, hef, hh⟩

/-- Local-to-global theorem for the topology tensor. -/
theorem topology_capacity (net : RedirectionIncidence E B) (μ : B → ℝ) (hμ : ∀ b, 1/2 ≤ μ b)
    (hμ1 : ∀ b, μ b ≤ 1) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (θ : B → B → ℝ)
    (hθ : ∀ b b', b ≠ b' → θ b b' + θ b' b = 1) (A : Finset E)
    (pot : B → ℝ → ℝ) (P : B → ℝ) (K : ℝ) (hK : 0 < K) (hP : (∑ b, P b) ≤ K)
    (σ : B → B) (hσ : ∀ b, σ (σ b) = b)
    (hslack : ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → ∀ b,
      0 ≤ blockSlack net (fun b => topoFactor (μ b) h) θ pot P A y b +
        blockSlack net (fun b => topoFactor (μ b) h) θ pot P A y (σ b)) :
    Capacity (topologyArray net μ h) A K := by
  rw [topologyArray_eq_blockArray net μ h h0]
  exact capacity_of_slacks net _ (by positivity) _ (topo_positiveFactors net μ hμ h h0) θ hθ A
    (topo_signedFactors net μ hμ hμ1 h h0 h1 A) pot P K hK hP σ hσ hslack

end PoissonReserve.Paper1
