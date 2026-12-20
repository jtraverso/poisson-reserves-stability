module

public import PoissonReserve.Paper1.SupportGeometry
public import PoissonReserve.Paper1.AuxiliaryContraction

/-!
# P3: the topology-selective tensor of R030

On a block with two outputs and one input in the full support, the local factor at one pinned
output and one pinned input, `1 + x/2` with `x = h/(3+h)`, is raised to `1 + μ_m x`, where `m`
counts its shared outputs. Every other factor is unchanged. The result is a majorant.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] {o : Bool}

/-- `μ = (1/2, 66/125, 131/250)`. -/
def topologyCoeff (o : Bool) (m : ℕ) : ℝ := if o then 1/2 else if m = 1 then 66/125 else if m = 2 then 131/250 else 1/2

open Classical in
/-- Block coefficient: selective on full OOI blocks, the original `1/2` elsewhere. -/
def blockMu (o : Bool) (net : RedirectionIncidence E B) (b : B) : ℝ :=
  if FullOOI net b then topologyCoeff o (sharedOut net b).card else 1/2

/-- Multiplicative gain at local pinned counts `(k,l)`. -/
def topologyGain (μ h : ℝ) (k l : ℕ) : ℝ :=
  if k = 1 ∧ l = 1 then (1 + μ * (h/(3+h))) / (1 + 1/2 * (h/(3+h))) else 1

def topologyArray (net : RedirectionIncidence E B) (μ : B → ℝ) (h : ℝ) (A : Finset E) : ℝ :=
  redirectionInclusion net h A * ∏ b, topologyGain (μ b) h
    (outgoingEdges net.source A b).card (incomingEdges net.requester A b).card

theorem topologyCoeff_ge (m : ℕ) : 1/2 ≤ topologyCoeff o m := by
  unfold topologyCoeff; split_ifs <;> norm_num

theorem blockMu_ge (net : RedirectionIncidence E B) (b : B) : 1/2 ≤ blockMu o net b := by
  unfold blockMu; split_ifs
  · exact topologyCoeff_ge _
  · exact le_rfl

theorem topologyGain_ge_one (μ h : ℝ) (hμ : 1/2 ≤ μ) (h0 : 0 ≤ h) (k l : ℕ) :
    1 ≤ topologyGain μ h k l := by
  unfold topologyGain
  split_ifs
  · have hx : 0 ≤ h/(3+h) := by positivity
    rw [one_le_div (by positivity)]
    nlinarith
  · exact le_rfl

/-- The original local factor at `(1,1)` is `1 + x/2`. -/
theorem normalizedBlockFactor_one_one (h : ℝ) (h0 : 0 ≤ h) :
    normalizedBlockFactor 1 1 h = 1 + 1/2 * (h/(3+h)) := by
  have : (3 + h) ≠ 0 := by positivity
  have h2 : (1 + h/3) ≠ 0 := by positivity
  simp only [normalizedBlockFactor, blockFactor, Nat.descFactorial]
  push_cast
  field_simp
  ring

/-- The modified local factor at `(1,1)` is `1 + μ x`. -/
theorem modified_factor_one_one (μ h : ℝ) (h0 : 0 ≤ h) :
    normalizedBlockFactor 1 1 h * topologyGain μ h 1 1 = 1 + μ * (h/(3+h)) := by
  have h1 : (1 + 1/2 * (h/(3+h))) ≠ 0 := by positivity
  rw [normalizedBlockFactor_one_one h h0, topologyGain, ite_eq_left ⟨rfl, rfl⟩]
  field_simp

/-- Factorized form of the modified tensor. -/
theorem topologyArray_factorization (net : RedirectionIncidence E B) (μ : B → ℝ) (h : ℝ)
    (h0 : 0 ≤ h) (A : Finset E) :
    topologyArray net μ h A = ((3+h)/18)^A.card *
      ∏ b, (normalizedBlockFactor (outgoingEdges net.source A b).card
        (incomingEdges net.requester A b).card h *
          topologyGain (μ b) h (outgoingEdges net.source A b).card
            (incomingEdges net.requester A b).card) := by
  rw [topologyArray, redirectionInclusion_normalized net h h0 A, Finset.prod_mul_distrib, mul_assoc]

/-- **The topology tensor is a majorant** with unchanged empty value and singletons. -/
theorem topologyArray_majorant (net : RedirectionIncidence E B) (μ : B → ℝ)
    (hμ : ∀ b, 1/2 ≤ μ b) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Majorant (redirectionInclusion net h) (topologyArray net μ h) where
  pos A := mul_pos (redirectionInclusion_positive net h h0 A)
    (Finset.prod_pos fun b _ => lt_of_lt_of_le one_pos (topologyGain_ge_one _ h (hμ b) h0 _ _))
  le A := by
    refine le_mul_of_one_le_right (redirectionInclusion_positive net h h0 A).le ?_
    exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun b _ => topologyGain_ge_one _ h (hμ b) h0 _ _
  empty := by
    simp [topologyArray, redirectionInclusion_empty net h h0 h1, outgoingEdges, topologyGain]
  single e := by
    rw [topologyArray, Finset.prod_eq_one, mul_one]
    intro b _
    unfold topologyGain
    rw [ite_eq_right]
    rintro ⟨ho, hi⟩
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (outgoingEdges net.source {e} b).card)
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (by omega : 0 < (incomingEdges net.requester {e} b).card)
    simp only [outgoingEdges, incomingEdges, Finset.mem_filter, Finset.mem_singleton] at hf hg
    obtain ⟨rfl, h2⟩ := hf
    obtain ⟨rfl, h3⟩ := hg
    exact net.noLoop g (by rw [h2]; exact h3)

/-- The R030 tensor itself. -/
theorem selective_majorant (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Majorant (redirectionInclusion net h) (topologyArray net (blockMu o net) h) :=
  topologyArray_majorant net _ (blockMu_ge net) h h0 h1

end PoissonReserve.Paper1
