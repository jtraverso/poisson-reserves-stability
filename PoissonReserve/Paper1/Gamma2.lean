module

public import PoissonReserve.Paper1.Gamma2Bound
public import PoissonReserve.Paper1.WitnessP8Aux
public import PoissonReserve.DegreeTwoPhysical

/-!
# γ₂(V) = 58/(553 s): the exact degree-two reserve of the auxiliary law (R028 §3)

For every admissible physical network of `s` blocks `K_{3,2}`, every `h ∈ [0,1]` and every
nonnegative load `w`, the auxiliary law `V_h = physicalWeight net h` satisfies

`2 J₂(w) ≤ Λ(w)² (1 - (58/553)/s)`            (`physical_gamma2`, `physical_gamma2_reserve`),

and the constant is attained by the sixteen-edge witness of `WitnessP8` at `h = 1`, `s = 8`
(`gamma2_exact`, `gamma2_optimal`).

Route: compression to compatible supports (`physical_degree_two_transfer_nonneg`, a nonnegative
variant of `R019.physical_degree_two_transfer`), the exact pair inclusions
`q_{ef} = p² ρ_h(e,f)`, the domination `ρ_h ≤ zbar` (`ratio_le_zbar`), and the abstract
quadratic bound `zbar_quadratic_bound`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.Gamma2
open R019 R018

/-! ## Domination of the exact pair ratios -/

section Redirection
variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem conditionalOO_zero (h : ℝ) : conditionalOO 0 h = 1/2 := by norm_num [conditionalOO]
theorem conditionalOI_zero (h : ℝ) : conditionalOI 0 h = h/(2*(3+h)) := by norm_num [conditionalOI]
theorem conditionalII_zero (h : ℝ) : conditionalII 0 h = h^2/(3+h)^2 := by norm_num [conditionalII]

theorem oi_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : 0 ≤ h/(2*(3+h)) ∧ h/(2*(3+h)) ≤ 1/8 := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem ii_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : 0 ≤ h^2/(3+h)^2 ∧ h^2/(3+h)^2 ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem sourcePairFactor_bounds (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (e f : E) :
    0 ≤ sourcePairFactor net h ∅ e f ∧ sourcePairFactor net h ∅ e f ≤
      (if net.source f = net.source e then 3/2 else
        if net.requester f = some (net.source e) then 9/8 else 1) := by
  have hc := oi_bounds h h0 h1
  unfold sourcePairFactor
  rw [empty_blockPinType, conditionalOO_zero, conditionalOI_zero]
  split_ifs <;> constructor <;> linarith [hc.1, hc.2]

theorem requesterPairFactor_bounds (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (e f : E) (b : B) (he : net.requester e = some b) :
    0 ≤ requesterPairFactor net h ∅ f b ∧ requesterPairFactor net h ∅ f b ≤
      (if net.requester e = some (net.source f) then 9/8 else 1) := by
  have hc := oi_bounds h h0 h1
  have hi := ii_bounds h h0 h1
  unfold requesterPairFactor
  rw [empty_blockPinType, conditionalOI_zero, conditionalII_zero, he]
  by_cases h2 : net.source f = b
  · rw [if_pos h2, if_pos (by rw [h2])]; constructor <;> linarith [hc.1, hc.2]
  · have h3 : ¬ (some b = some (net.source f)) := fun h => h2 (Option.some_injective _ h).symm
    rw [if_neg h2, if_neg h3]
    split_ifs <;> constructor <;> linarith [hi.1, hi.2]

/-- The exact `V_h` pair ratio (empty pins) is dominated by the majorant `zbar`. -/
theorem ratio_le_zbar (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (e f : E) (hef : e ≠ f) :
    globalConditionalRatio net h ∅ e f ≤ zbar net.source net.requester e f := by
  have he : e ∉ (∅ : Finset E) := Finset.notMem_empty e
  have hf : f ∉ (∅ : Finset E) := Finset.notMem_empty f
  have hs := sourcePairFactor_bounds net h h0 h1 e f
  unfold zbar
  cases hreq : net.requester e with
  | none =>
      rw [globalConditionalRatio_private net h h0 ∅ e f he hf hef hreq,
        sourcePairFactor_exact net h h0 ∅ e f he hf hef]
      simp only [reduceCtorEq, if_false, mul_one]
      exact hs.2
  | some b =>
      rw [globalConditionalRatio_shared_factors net h h0 ∅ e f he hf hef b hreq]
      have hr := requesterPairFactor_bounds net h h0 h1 e f b hreq
      rw [hreq] at hr
      exact mul_le_mul hs.2 hr.2 hr.1 (by split_ifs <;> norm_num)

/-! ## Degree two of a coefficient array -/

omit [Fintype B] [DecidableEq B] in
theorem two_arrayCoefficient (q : Finset E → ℝ) (b : E → ℝ) :
    2 * arrayCoefficient q b 2 = ∑ e, ∑ f, (if e = f then 0 else q {e, f} * (b e * b f)) := by
  unfold arrayCoefficient
  rw [← Finset.sum_filter]
  have hset : (Finset.univ : Finset (Finset E)).filter (fun B => B.card = 2) =
      (Finset.univ : Finset E).powersetCard 2 := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [hset, WitnessP8.sum_powersetCard_two]
  have : ∀ e f : E, (if e = f then 0 else q {e, f} * ∏ x ∈ ({e, f} : Finset E), b x) =
      (if e = f then 0 else q {e, f} * (b e * b f)) := by
    intro e f
    by_cases hef : e = f
    · simp [hef]
    · simp [hef, Finset.prod_pair hef]
  simp_rw [this]
  ring

theorem out_card_le (net : RedirectionIncidence E B) (a : B) : (Out net.source a).card ≤ 2 :=
  source_column_capacity net.source net.column net.columnInjective a

theorem inc_card_le (net : RedirectionIncidence E B) (a : B) :
    (Out net.source a).card + (Inc net.requester a).card ≤ 3 := by
  have h1 := outgoing_incoming_card net.source net.requester net.noLoop Finset.univ a
  have h2 := block_row_capacity net.source net.requester net.slot net.rowInjective a
  change (outgoingEdges net.source Finset.univ a).card +
    (incomingEdges net.requester Finset.univ a).card ≤ 3
  omega

/-- **γ₂ on a compatible support.** -/
theorem redirection_gamma2 (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hs : 0 < Fintype.card B) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    2 * arrayCoefficient (redirectionInclusion net h) b 2 ≤
      (1 - (58/553) / (Fintype.card B : ℝ)) * (((3+h)/18) * (∑ e, b e)) ^ 2 := by
  rw [two_arrayCoefficient]
  have hterm : ∀ e f, (if e = f then 0 else redirectionInclusion net h {e, f} * (b e * b f)) ≤
      ((3+h)/18)^2 * (if e = f then 0 else zbar net.source net.requester e f * b e * b f) := by
    intro e f
    by_cases hef : e = f
    · simp [hef]
    · rw [if_neg hef, if_neg hef, WitnessP8.redirectionInclusion_pair net h h0 e f]
      have hr := ratio_le_zbar net h h0 h1 e f hef
      have hbb : 0 ≤ b e * b f := mul_nonneg (hb e) (hb f)
      have hp : 0 ≤ ((3+h)/18)^2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hp hbb)]
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) =>
    Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => hterm e f))
  simp only [← Finset.mul_sum] at hsum
  have hbound := zbar_quadratic_bound net.source net.requester b net.noLoop hb
    (out_card_le net) (inc_card_le net) hs
  have hp : 0 ≤ ((3+h)/18)^2 := sq_nonneg _
  calc _ ≤ _ := hsum
    _ ≤ ((3+h)/18)^2 * ((1 - (58/553) / (Fintype.card B : ℝ)) * (∑ e, b e) ^ 2) :=
        mul_le_mul_of_nonneg_left hbound hp
    _ = _ := by ring

end Redirection

/-! ## The physical sampler -/

section Physical
variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- Degree-two compression for the physical sampler, from bounds on nonnegative loads of its
compatible restrictions (nonnegative variant of `R019.physical_degree_two_transfer`). -/
theorem physical_degree_two_transfer_nonneg (net : PhysicalIncidence E B R) (h C : ℝ)
    (hrestricted : ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S) (b : S → ℝ),
      (∀ e, 0 ≤ b e) →
      2 * arrayCoefficient (redirectionInclusion (restrictIncidence net S hS) h) b 2 ≤
        C * (((3+h)/18)*(∑ e, b e))^2)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    2 * (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff 2 ≤
      C * (((3+h)/18)*(∑ e, b e))^2 := by
  have hM := physical_lawCompatible net h
  have hF : AffineConflict (homogeneousMoment (physicalWeight net h) (physicalOutput net) 2)
      (physicalCompatible net) := by
    have heq : homogeneousMoment (physicalWeight net h) (physicalOutput net) 2 =
        cliquePolynomial (compatibleDegreeFamily (physicalCompatible net) 2)
          (inclusionMass (physicalWeight net h) (physicalOutput net)) := by
      funext x
      exact homogeneousMoment_cliquePolynomial _ _ hM 2 x
    rw [heq]
    exact affineConflict_cliquePolynomial _ _ (compatibleDegreeFamily_compatible _ 2)
  have hbound : homogeneousMoment (physicalWeight net h) (physicalOutput net) 2 b ≤
      C * (((3+h)/18)*(∑ e, b e))^2 / 2 := by
    apply bound_from_compatible_support hF (fun x => C * (((3+h)/18)*x)^2/2) _ b hb
    intro c hc hcompat
    let S := support c
    have hS := compatible_support_set net c hcompat
    have hs := hrestricted S hS (fun e => c e.val) (fun e => hc _)
    rw [activity_sum_support c hc] at hs
    rw [← generatingPolynomial_coeff,
      physical_coefficient_restrict net h S hS c (activity_zero_off_support c hc) 2]
    change _ ≤ C * (((3+h)/18)*(∑ e, c e))^2 / 2
    nlinarith
  rw [← generatingPolynomial_coeff] at hbound
  nlinarith

/-- **γ₂(V) = 58/(553 s), the universal bound.** For every admissible physical network with
`s ≥ 1` blocks, every `h ∈ [0,1]` and every nonnegative load,
`2 J₂ ≤ (1 - (58/553)/s) (p ∑ w)²` with `p = (3+h)/18`. -/
theorem physical_gamma2 (net : PhysicalIncidence E B R) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hs : 0 < Fintype.card B) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    2 * (generatingPolynomial (physicalWeight net h) (physicalOutput net) w).coeff 2 ≤
      (1 - (58/553) / (Fintype.card B : ℝ)) * (((3+h)/18) * (∑ e, w e)) ^ 2 :=
  physical_degree_two_transfer_nonneg net h _
    (fun S hS b hb => redirection_gamma2 (restrictIncidence net S hS) h h0 h1 hs b hb) w hw

theorem physical_lawIntensity (net : PhysicalIncidence E B R) (h : ℝ) (w : E → ℝ) :
    lawIntensity (physicalWeight net h) (physicalOutput net) w = ((3+h)/18) * ∑ e, w e := by
  unfold lawIntensity
  simp only [physical_marginal]
  rw [← Finset.mul_sum]

/-- The same bound in the reserve form `J₂ ≤ Λ²/2! · C₂(γ)` with `γ = (58/553)/s`. -/
theorem physical_gamma2_reserve (net : PhysicalIncidence E B R) (h : ℝ) (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (hs : 0 < Fintype.card B) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (generatingPolynomial (physicalWeight net h) (physicalOutput net) w).coeff 2 ≤
      lawIntensity (physicalWeight net h) (physicalOutput net) w ^ 2 / (Nat.factorial 2 : ℝ) *
        degreeProfile ((58/553) / (Fintype.card B : ℝ)) 2 := by
  have := physical_gamma2 net h h0 h1 hs w hw
  rw [WitnessP8.degreeProfile_two, physical_lawIntensity]
  norm_num
  linarith

end Physical

/-! ## Exactness: the witness attains the constant -/

theorem witness_card : Fintype.card WitnessP8.WB = 8 := by simp [WitnessP8.WB]

/-- **γ₂(V) = 58/(553 s), exact.** The universal bound, together with equality for the
sixteen-edge eight-block witness of R028 at `h = 1`. -/
theorem gamma2_exact :
    (∀ {E B R : Type} [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
        [DecidableEq R] (net : PhysicalIncidence E B R) (h : ℝ), 0 ≤ h → h ≤ 1 →
        0 < Fintype.card B → ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
        2 * (generatingPolynomial (physicalWeight net h) (physicalOutput net) w).coeff 2 ≤
          lawIntensity (physicalWeight net h) (physicalOutput net) w ^ 2 *
            (1 - (58/553) / (Fintype.card B : ℝ))) ∧
    2 * (generatingPolynomial (physicalWeight WitnessP8.wNet.toPhysicalIncidence 1)
        (physicalOutput WitnessP8.wNet.toPhysicalIncidence) WitnessP8.wLoad).coeff 2 =
      lawIntensity (physicalWeight WitnessP8.wNet.toPhysicalIncidence 1)
        (physicalOutput WitnessP8.wNet.toPhysicalIncidence) WitnessP8.wLoad ^ 2 *
          (1 - (58/553) / (Fintype.card WitnessP8.WB : ℝ)) := by
  refine ⟨fun net h h0 h1 hs w hw => ?_, ?_⟩
  · have := physical_gamma2 net h h0 h1 hs w hw
    rw [physical_lawIntensity]
    linarith
  · rw [witness_card]
    exact_mod_cast WitnessP8.aux_degree_two_exact

/-- **Optimality.** No constant `g > 58/553` satisfies `2 J₂ ≤ Λ² (1 - g/s)` on the witness
(`s = 8`, `h = 1`, nonnegative load `wLoad`). -/
theorem gamma2_optimal (g : ℝ)
    (hg : 2 * (generatingPolynomial (physicalWeight WitnessP8.wNet.toPhysicalIncidence 1)
        (physicalOutput WitnessP8.wNet.toPhysicalIncidence) WitnessP8.wLoad).coeff 2 ≤
      lawIntensity (physicalWeight WitnessP8.wNet.toPhysicalIncidence 1)
        (physicalOutput WitnessP8.wNet.toPhysicalIncidence) WitnessP8.wLoad ^ 2 *
          (1 - g / (Fintype.card WitnessP8.WB : ℝ))) :
    g ≤ 58/553 := by
  rw [witness_card, WitnessP8.aux_coeff_two, WitnessP8.aux_intensity] at hg
  norm_num at hg
  linarith

end PoissonReserve.Paper1.Gamma2
