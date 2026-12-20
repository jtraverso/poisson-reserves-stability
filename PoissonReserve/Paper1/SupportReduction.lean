module

public import PoissonReserve.Paper1.GateAwareTransfer
public import PoissonReserve.PhysicalCompression

/-!
# P2: degreewise reduction to a compatible support

`AuxiliaryBound u j S U` is the statement P3 must supply: a normalized factorial bound for the
auxiliary array on one compatible support. Compression keeps the total activity, hence the
intensity, and may choose a different support at each degree.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

/-- Normalized degree-`j` bound `U` for `V_u` on every compatible support. -/
def AuxiliaryBound (net : PhysicalIncidence E B R) (u : ℝ) (j : ℕ) (U : ℝ) : Prop :=
  ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S) (b : S → ℝ), (∀ e, 0 ≤ b e) →
    (j.factorial : ℝ) * arrayCoefficient (redirectionInclusion (restrictIncidence net S hS) u) b j ≤
      ((3 + u) / 18 * ∑ e, b e) ^ j * U

theorem auxiliary_bound_all_weights (net : PhysicalIncidence E B R) (u : ℝ) (j : ℕ) (U : ℝ)
    (h : AuxiliaryBound net u j U) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (j.factorial : ℝ) *
      (generatingPolynomial (physicalWeight net u) (physicalOutput net) w).coeff j ≤
      ((3 + u) / 18 * ∑ e, w e) ^ j * U := by
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hM := physical_lawCompatible net u
  have hF : AffineConflict (homogeneousMoment (physicalWeight net u) (physicalOutput net) j)
      (physicalCompatible net) := by
    have heq : homogeneousMoment (physicalWeight net u) (physicalOutput net) j =
        cliquePolynomial (compatibleDegreeFamily (physicalCompatible net) j)
          (inclusionMass (physicalWeight net u) (physicalOutput net)) := by
      funext x
      exact homogeneousMoment_cliquePolynomial _ _ hM j x
    rw [heq]
    exact affineConflict_cliquePolynomial _ _ (compatibleDegreeFamily_compatible _ j)
  have key : homogeneousMoment (physicalWeight net u) (physicalOutput net) j w ≤
      ((3 + u) / 18 * ∑ e, w e) ^ j * U / j.factorial := by
    apply bound_from_compatible_support hF
      (fun x => ((3 + u) / 18 * x) ^ j * U / (j.factorial : ℝ)) _ w hw
    intro c hc hcompat
    rw [← generatingPolynomial_coeff, physical_coefficient_restrict net u (support c)
      (compatible_support_set net c hcompat) c (activity_zero_off_support c hc) j,
      le_div_iff₀ hf, mul_comm]
    have hb := h (support c) (compatible_support_set net c hcompat) (fun e => c e.val)
      fun e => hc e.val
    rw [activity_sum_support c hc] at hb
    exact hb
  rw [generatingPolynomial_coeff]
  rw [le_div_iff₀ hf] at key
  linarith

variable [Nonempty (BankState V)]

/-- **P2, rescue law.** Any bound for the auxiliary law on compatible supports passes to the
marked law, normalized by its exact marginal, at the price `(1 - A'_d)^{-j}`. -/
theorem rescue_from_auxiliary (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 13≤d)
    (hodd : d%2=1) (hj : 2≤j) (hphys : 2*j≤d+1) (t : ℝ) (ht : 0≤t) (ht1 : t≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) (U : ℝ) (hU : 0≤U)
    (haux : AuxiliaryBound net.toPhysicalIncidence (rescueRefinedTime d j t) j U) :
    (j.factorial : ℝ) *
      (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) w).coeff j ≤
      (rescuePathMarginal d t*∑ e, w e)^j*((1-bankLoss d j)^j)⁻¹*U :=
  rescue_transfer net emb d j hV hd hodd hj hphys t ht ht1 w hw U hU
    (auxiliary_bound_all_weights _ _ j U haux w hw)

/-- **P2, redirection law.** -/
theorem redirection_from_auxiliary (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 13≤d)
    (hodd : d%2=1) (hj : 2≤j) (hphys : 2*j≤d+1) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) (U : ℝ) (hU : 0≤U)
    (haux : AuxiliaryBound net.toPhysicalIncidence (h*repairEta d j) j U) :
    (j.factorial : ℝ) *
      (generatingPolynomial (markedRedirectionWeight net emb h)
        (markedRedirectionPathOutput net emb) w).coeff j ≤
      (R016.redirectionMarginal d h*∑ e, w e)^j*((1-bankLoss d j)^j)⁻¹*U := by
  refine redirection_transfer net emb d j hV hd hodd hj hphys h h0 h1 w hw U hU ?_
  have hb := auxiliary_bound_all_weights _ _ j U haux w hw
  rwa [mul_comm h] at hb ⊢

/-- The auxiliary times fed to P3 lie in `[0, q/g₁]`, below one. -/
theorem auxiliary_times (d j t : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (0 ≤ rescueRefinedTime d j t ∧ rescueRefinedTime d j t ≤ repairEta d j) ∧
      (0 ≤ t * repairEta d j ∧ t * repairEta d j ≤ repairEta d j) ∧ repairEta d j ≤ 1 := by
  have h := rescue_refined_time_interval d j t hd hj ht ht1
  have hq := repairSurvival_bounds d j hd hj
  have hη : repairSurvival d j / repairGateMean d j = repairEta d j := by
    unfold repairGateMean repairEta
    rw [div_div_eq_mul_div, mul_comm]
  rw [hη] at h
  have h0 : 0 ≤ repairEta d j := h.1.trans h.2.1
  exact ⟨⟨h.1, h.2.1⟩, ⟨mul_nonneg ht h0, mul_le_of_le_one_left h0 ht1⟩, h.2.2⟩

end PoissonReserve.Paper1
