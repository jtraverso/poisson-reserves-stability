module

public import PoissonReserve.Paper1.TwoSevenSupport

/-!
# From bounds by support type to the factorial profile of a law

`ts_support` closes degrees `2, 3, 4` on one compatible support; `ts_profile` compresses an
arbitrary nonnegative weight onto a compatible support (`bound_from_compatible_support`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem degreeProfile27_nonneg (j : ℕ) (hj : j ≤ 4) : 0 ≤ degreeProfile γ27 j := by
  interval_cases j <;> norm_num [degreeProfile, Finset.prod_range_succ]

theorem sum_three_eq {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : E → ℝ) :
    (∑ e ∈ ({a, b, c} : Finset E), w e) = w a + w b + w c := by
  simp [Finset.sum_insert, hab, hac, hbc]; ring

theorem sum_four_eq {a b c d : E} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (w : E → ℝ) :
    (∑ e ∈ ({a, b, c, d} : Finset E), w e) = w a + w b + w c + w d := by
  simp [Finset.sum_insert, hab, hac, had, hbc, hbd, hcd]; ring

theorem ts_support {net : PhysicalIncidence E B R} {incl : Finset E → ℝ} {p s dpp dps dss : ℝ}
    (H : TwoSevenHyp net incl p s dpp dps dss) (hB : Fintype.card B = 2) (T : Finset E)
    (hT : compatibleSet (physicalCompatible net) T) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (j : ℕ)
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    (j.factorial : ℝ) * (∑ S ∈ T.powersetCard j, incl S * monomial S w) ≤
      (p * ∑ e ∈ T, w e) ^ j * degreeProfile γ27 j := by
  have hc : T.card ≤ 4 := by have := compatible_card_le net T hT; rwa [hB] at this
  have hR : 0 ≤ (p * ∑ e ∈ T, w e) ^ j * degreeProfile γ27 j :=
    mul_nonneg (pow_nonneg (mul_nonneg H.p0 (Finset.sum_nonneg fun e _ => hw e)) j)
      (degreeProfile27_nonneg j hj4)
  by_cases hlt : T.card < j
  · rw [Finset.powersetCard_eq_empty.2 hlt]
    simpa using hR
  push_neg at hlt
  have f2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have f3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have f4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  interval_cases j
  · rcases (by omega : T.card = 2 ∨ T.card = 3 ∨ T.card = 4) with h | h | h
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
      simp only [sum_pc_two_two hab, monomial_two hab, Finset.sum_pair hab, f2,
        degreeProfile27_two]
      exact ts_deg2_card2 H a b hab hT w hw
    · obtain ⟨a, b, c, hab, hac, hbc, rfl, hs, hs'⟩ := three_layout net hB T hT h
      simp only [sum_pc_two_three hab hac hbc, monomial_two hab, monomial_two hac,
        monomial_two hbc, sum_three_eq hab hac hbc, f2, degreeProfile27_two]
      exact ts_deg2_card3 H a b c hab hac hbc hT hs hs' w hw
    · obtain ⟨u, e, v, f, hue, huv, huf, hev, hef, hvf, rfl, hse, hsf, hsuv, hru, hrv⟩ :=
        four_layout net hB T hT h
      simp only [sum_pc_two_four hue huv huf hev hef hvf, monomial_two hue, monomial_two huv,
        monomial_two huf, monomial_two hev, monomial_two hef, monomial_two hvf,
        sum_four_eq hue huv huf hev hef hvf, f2, degreeProfile27_two]
      exact ts_deg2_card4 H u e v f hue huv huf hev hef hvf hT hse hsf hsuv hru hrv w hw
  · rcases (by omega : T.card = 3 ∨ T.card = 4) with h | h
    · obtain ⟨a, b, c, hab, hac, hbc, rfl, hs, hs'⟩ := three_layout net hB T hT h
      simp only [sum_pc_three_three hab hac hbc, monomial_three hab hac hbc,
        sum_three_eq hab hac hbc, f3, degreeProfile27_three]
      exact ts_deg3_card3 H a b c hab hac hbc hT hs hs' w hw
    · obtain ⟨u, e, v, f, hue, huv, huf, hev, hef, hvf, rfl, hse, hsf, hsuv, hru, hrv⟩ :=
        four_layout net hB T hT h
      simp only [sum_pc_three_four hue huv huf hev hef hvf, monomial_three hue huv hev,
        monomial_three hue huf hef, monomial_three huv huf hvf, monomial_three hev hef hvf,
        sum_four_eq hue huv huf hev hef hvf, f3, degreeProfile27_three]
      exact ts_deg3_card4 H u e v f hue huv huf hev hef hvf hT hse hsf hsuv hru hrv w hw
  · have h : T.card = 4 := by omega
    obtain ⟨u, e, v, f, hue, huv, huf, hev, hef, hvf, rfl, hse, hsf, hsuv, hru, hrv⟩ :=
      four_layout net hB T hT h
    simp only [sum_pc_four_four hue huv huf hev hef hvf, monomial_four hue huv huf hev hef hvf,
      sum_four_eq hue huv huf hev hef hvf, f4, degreeProfile27_four]
    exact ts_deg4_card4 H u e v f hue huv huf hev hef hvf hT w hw

theorem ts_profile {Ω : Type*} [Fintype Ω] {net : PhysicalIncidence E B R}
    (hB : Fintype.card B = 2) (μ : Ω → ℝ) (M : Ω → Finset E)
    (hM : lawCompatible (physicalCompatible net) μ M) {p s dpp dps dss : ℝ}
    (H : TwoSevenHyp net (inclusionMass μ M) p s dpp dps dss) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (j : ℕ) (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    (j.factorial : ℝ) * (generatingPolynomial μ M w).coeff j ≤
      (p * ∑ e, w e) ^ j * degreeProfile γ27 j := by
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hF : AffineConflict (homogeneousMoment μ M j) (physicalCompatible net) := by
    have heq : homogeneousMoment μ M j =
        cliquePolynomial (compatibleDegreeFamily (physicalCompatible net) j)
          (inclusionMass μ M) := by
      funext x
      exact homogeneousMoment_cliquePolynomial _ _ hM j x
    rw [heq]
    exact affineConflict_cliquePolynomial _ _ (compatibleDegreeFamily_compatible _ j)
  have key : homogeneousMoment μ M j w ≤
      (p * intensity w) ^ j * degreeProfile γ27 j / j.factorial := by
    apply bound_from_compatible_support hF
      (fun x => (p * x) ^ j * degreeProfile γ27 j / (j.factorial : ℝ)) _ w hw
    intro c hc hcompat
    rw [le_div_iff₀ hf, homogeneousMoment_inclusions, moment_support _ c hc j]
    have hT := compatible_support_set net c hcompat
    have h := ts_support H hB (support c) hT c hc j hj2 hj4
    have hsum : (∑ e ∈ support c, c e) = intensity c := by
      unfold intensity
      exact Finset.sum_subset (Finset.subset_univ _)
        (fun e _ he => activity_zero_off_support c hc e he)
    rw [hsum] at h
    linarith
  rw [generatingPolynomial_coeff]
  rw [le_div_iff₀ hf] at key
  unfold intensity at key
  linarith

end PoissonReserve.Paper1
