module

public import PoissonReserve.Paper1.TwoSevenProfile
public import PoissonReserve.Paper1.TwoBlockOptimalScalars

@[expose] public section

/-! Assembly of the reserve from the degree-two inequality on rank-four supports. -/

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

private theorem optimalProfile_nonneg (j : ℕ) (hj : j ≤ 4) :
    0 ≤ degreeProfile twoBlockOptimalReserve j := by
  interval_cases j <;> norm_num [degreeProfile, twoBlockOptimalReserve, Finset.prod_range_succ]

private theorem optimalProfile_two : degreeProfile twoBlockOptimalReserve 2 = 1 - twoBlockOptimalReserve := by
  simp [degreeProfile, Finset.prod_range_succ]

section SupportCases

variable {net : PhysicalIncidence E B R} {incl : Finset E → ℝ} {p s dpp dps dss : ℝ}
  (H : TwoSevenHyp net incl p s dpp dps dss)
include H

private theorem optimal_deg2_card2 (a b : E) (hab : a ≠ b)
    (hT : compatibleSet (physicalCompatible net) {a, b}) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    2 * (incl {a, b} * (w a * w b)) ≤ (p * (w a + w b)) ^ 2 * (1 - twoBlockOptimalReserve) := by
  have h1 := mul_le_mul_of_nonneg_right (ts_pair_le H a b hab hT) (mul_nonneg (hw a) (hw b))
  have h2 := deg2_two_ineq (77 / 50 * p ^ 2) ((1 - twoBlockOptimalReserve) * p ^ 2) (w a) (w b) (hw a) (hw b)
    (by norm_num [twoBlockOptimalReserve] <;> positivity)
    (by norm_num [twoBlockOptimalReserve] <;> nlinarith [sq_nonneg p])
  linear_combination 2 * h1 + h2

private theorem optimal_deg2_card3 (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : compatibleSet (physicalCompatible net) {a, b, c}) (hs : net.source a = net.source b)
    (hs' : net.source c ≠ net.source a) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    2 * (incl {a, b} * (w a * w b) + incl {a, c} * (w a * w c) + incl {b, c} * (w b * w c)) ≤
      (p * (w a + w b + w c)) ^ 2 * (1 - twoBlockOptimalReserve) := by
  have c1 : compatibleSet (physicalCompatible net) {a, b} :=
    compatibleSet_subset hT (by intro x; simp; tauto)
  have c2 : compatibleSet (physicalCompatible net) {a, c} :=
    compatibleSet_subset hT (by intro x; simp; tauto)
  have c3 : compatibleSet (physicalCompatible net) {b, c} :=
    compatibleSet_subset hT (by intro x; simp; tauto)
  have b1 := (H.same2 a b hab c1 hs).trans H.sBound
  have b2 := (H.diff2 a c hac c2 (fun h => hs' h.symm)).trans H.dBound
  have b3 := (H.diff2 b c hbc c3 (fun h => hs' (h.symm.trans hs.symm))).trans H.dBound
  have h1 := mul_le_mul_of_nonneg_right b1 (mul_nonneg (hw a) (hw b))
  have h2 := mul_le_mul_of_nonneg_right b2 (mul_nonneg (hw a) (hw c))
  have h3 := mul_le_mul_of_nonneg_right b3 (mul_nonneg (hw b) (hw c))
  have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
  have Q := deg2_three_ineq (77 / 50 * p ^ 2) (127 / 100 * p ^ 2) ((1 - twoBlockOptimalReserve) * p ^ 2)
    (w a) (w b) (w c) (hw a) (hw b) (hw c) (by positivity) (by norm_num [twoBlockOptimalReserve] <;> nlinarith)
    (by norm_num [twoBlockOptimalReserve] <;> positivity)
    (by norm_num [twoBlockOptimalReserve] <;> nlinarith [mul_nonneg hp2 hp2])
  linear_combination 2 * h1 + 2 * h2 + 2 * h3 + Q

private theorem optimal_deg3_card3 (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : compatibleSet (physicalCompatible net) {a, b, c}) (hs : net.source a = net.source b)
    (hs' : net.source c ≠ net.source a) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    6 * (incl {a, b, c} * (w a * w b * w c)) ≤
      (p * (w a + w b + w c)) ^ 3 * degreeProfile twoBlockOptimalReserve 3 := by
  have b1 := H.tri a b c hab hac hbc hT hs hs'
  have h1 := mul_le_mul_of_nonneg_right b1
    (mul_nonneg (mul_nonneg (hw a) (hw b)) (hw c))
  have Q := optimalReserve_deg3_three p (w a) (w b) (w c) H.p0 (hw a) (hw b) (hw c)
  linear_combination 6 * h1 + Q

private theorem optimal_deg3_card4 (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f) (hev : e ≠ v)
    (hef : e ≠ f) (hvf : v ≠ f) (hT : compatibleSet (physicalCompatible net) {u, e, v, f})
    (hse : net.source e = net.source u) (hsf : net.source f = net.source v)
    (hsuv : net.source u ≠ net.source v) (hru : net.requester u = none)
    (hrv : net.requester v = none) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    6 * (incl {u, e, v} * (w u * w e * w v) + incl {u, e, f} * (w u * w e * w f) +
      incl {u, v, f} * (w u * w v * w f) + incl {e, v, f} * (w e * w v * w f)) ≤
      (p * (w u + w e + w v + w f)) ^ 3 * degreeProfile twoBlockOptimalReserve 3 := by
  have sub : ∀ x y z, x ∈ ({u, e, v, f} : Finset E) → y ∈ ({u, e, v, f} : Finset E) →
      z ∈ ({u, e, v, f} : Finset E) → compatibleSet (physicalCompatible net) {x, y, z} := by
    intro x y z hx hy hz
    exact compatibleSet_subset hT (by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption)
  have b1 := H.tri1 u e v hue huv hev (sub u e v (by simp) (by simp) (by simp)) hse.symm
    (Ne.symm hsuv) hru hrv
  have b2 := H.tri2 u e f hue huf hef (sub u e f (by simp) (by simp) (by simp)) hse.symm
    (by rw [hsf]; exact Ne.symm hsuv) hru
  have b3 : incl {u, v, f} ≤ 44 / 25 * p ^ 3 := by
    have : ({u, v, f} : Finset E) = {v, f, u} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]
    exact H.tri1 v f u hvf (Ne.symm huv) (Ne.symm huf) (sub v f u (by simp) (by simp) (by simp))
      hsf.symm hsuv hrv hru
  have b4 : incl {e, v, f} ≤ 127 / 50 * p ^ 3 := by
    have : ({e, v, f} : Finset E) = {v, f, e} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]
    exact H.tri2 v f e hvf (Ne.symm hev) (Ne.symm hef) (sub v f e (by simp) (by simp) (by simp))
      hsf.symm (by rw [hse]; exact hsuv) hrv
  have m1 : 0 ≤ w u * w e * w v := by have := hw u; have := hw e; have := hw v; positivity
  have m2 : 0 ≤ w u * w e * w f := by have := hw u; have := hw e; have := hw f; positivity
  have m3 : 0 ≤ w u * w v * w f := by have := hw u; have := hw v; have := hw f; positivity
  have m4 : 0 ≤ w e * w v * w f := by have := hw e; have := hw v; have := hw f; positivity
  have h1 := mul_le_mul_of_nonneg_right b1 m1
  have h2 := mul_le_mul_of_nonneg_right b2 m2
  have h3 := mul_le_mul_of_nonneg_right b3 m3
  have h4 := mul_le_mul_of_nonneg_right b4 m4
  have Q := optimalReserve_deg3_four p (w u) (w e) (w v) (w f) H.p0 (hw u) (hw e) (hw v) (hw f)
  linear_combination 6 * h1 + 6 * h2 + 6 * h3 + 6 * h4 + Q

private theorem optimal_deg4_card4 (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f) (hev : e ≠ v)
    (hef : e ≠ f) (hvf : v ≠ f) (hT : compatibleSet (physicalCompatible net) {u, e, v, f})
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    24 * (incl {u, e, v, f} * (w u * w e * w v * w f)) ≤
      (p * (w u + w e + w v + w f)) ^ 4 * degreeProfile twoBlockOptimalReserve 4 := by
  have hc : ({u, e, v, f} : Finset E).card = 4 := by
    simp [hue, huv, huf, hev, hef, hvf]
  have b1 := H.quad _ hT hc
  have m : 0 ≤ w u * w e * w v * w f := by
    have := hw u; have := hw e; have := hw v; have := hw f; positivity
  have h1 := mul_le_mul_of_nonneg_right b1 m
  have Q := optimalReserve_deg4_four p (w u) (w e) (w v) (w f) H.p0 (hw u) (hw e) (hw v) (hw f)
  linear_combination 24 * h1 + Q

end SupportCases

private theorem optimal_support {net : PhysicalIncidence E B R} {incl : Finset E → ℝ} {p s dpp dps dss : ℝ}
    (H : TwoSevenHyp net incl p s dpp dps dss) (hB : Fintype.card B = 2) (T : Finset E)
    (hT : compatibleSet (physicalCompatible net) T)
    (hFour : T.card = 4 → ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      2 * (∑ S ∈ T.powersetCard 2, incl S * monomial S w) ≤
        (p * ∑ e ∈ T, w e) ^ 2 * degreeProfile twoBlockOptimalReserve 2) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (j : ℕ)
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    (j.factorial : ℝ) * (∑ S ∈ T.powersetCard j, incl S * monomial S w) ≤
      (p * ∑ e ∈ T, w e) ^ j * degreeProfile twoBlockOptimalReserve j := by
  have hc : T.card ≤ 4 := by have := compatible_card_le net T hT; rwa [hB] at this
  have hR : 0 ≤ (p * ∑ e ∈ T, w e) ^ j * degreeProfile twoBlockOptimalReserve j :=
    mul_nonneg (pow_nonneg (mul_nonneg H.p0 (Finset.sum_nonneg fun e _ => hw e)) j)
      (optimalProfile_nonneg j hj4)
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
        optimalProfile_two]
      exact optimal_deg2_card2 H a b hab hT w hw
    · obtain ⟨a, b, c, hab, hac, hbc, rfl, hs, hs'⟩ := three_layout net hB T hT h
      simp only [sum_pc_two_three hab hac hbc, monomial_two hab, monomial_two hac,
        monomial_two hbc, sum_three_eq hab hac hbc, f2, optimalProfile_two]
      exact optimal_deg2_card3 H a b c hab hac hbc hT hs hs' w hw
    · simpa only [f2] using hFour h w hw
  · rcases (by omega : T.card = 3 ∨ T.card = 4) with h | h
    · obtain ⟨a, b, c, hab, hac, hbc, rfl, hs, hs'⟩ := three_layout net hB T hT h
      simp only [sum_pc_three_three hab hac hbc, monomial_three hab hac hbc,
        sum_three_eq hab hac hbc, f3]
      exact optimal_deg3_card3 H a b c hab hac hbc hT hs hs' w hw
    · obtain ⟨u, e, v, f, hue, huv, huf, hev, hef, hvf, rfl, hse, hsf, hsuv, hru, hrv⟩ :=
        four_layout net hB T hT h
      simp only [sum_pc_three_four hue huv huf hev hef hvf, monomial_three hue huv hev,
        monomial_three hue huf hef, monomial_three huv huf hvf, monomial_three hev hef hvf,
        sum_four_eq hue huv huf hev hef hvf, f3]
      exact optimal_deg3_card4 H u e v f hue huv huf hev hef hvf hT hse hsf hsuv hru hrv w hw
  · have h : T.card = 4 := by omega
    obtain ⟨u, e, v, f, hue, huv, huf, hev, hef, hvf, rfl, hse, hsf, hsuv, hru, hrv⟩ :=
      four_layout net hB T hT h
    simp only [sum_pc_four_four hue huv huf hev hef hvf, monomial_four hue huv huf hev hef hvf,
      sum_four_eq hue huv huf hev hef hvf, f4]
    exact optimal_deg4_card4 H u e v f hue huv huf hev hef hvf hT w hw

theorem optimal_profile {Ω : Type*} [Fintype Ω] {net : PhysicalIncidence E B R}
    (hB : Fintype.card B = 2) (μ : Ω → ℝ) (M : Ω → Finset E)
    (hM : lawCompatible (physicalCompatible net) μ M) {p s dpp dps dss : ℝ}
    (H : TwoSevenHyp net (inclusionMass μ M) p s dpp dps dss)
    (hFour : ∀ T : Finset E, compatibleSet (physicalCompatible net) T → T.card = 4 →
      ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
        2 * (∑ S ∈ T.powersetCard 2, inclusionMass μ M S * monomial S w) ≤
          (p * ∑ e ∈ T, w e) ^ 2 * degreeProfile twoBlockOptimalReserve 2)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (j : ℕ) (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    (j.factorial : ℝ) * (generatingPolynomial μ M w).coeff j ≤
      (p * ∑ e, w e) ^ j * degreeProfile twoBlockOptimalReserve j := by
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
      (p * intensity w) ^ j * degreeProfile twoBlockOptimalReserve j / j.factorial := by
    apply bound_from_compatible_support hF
      (fun x => (p * x) ^ j * degreeProfile twoBlockOptimalReserve j / (j.factorial : ℝ)) _ w hw
    intro c hc hcompat
    rw [le_div_iff₀ hf, homogeneousMoment_inclusions, moment_support _ c hc j]
    have hT := compatible_support_set net c hcompat
    have h := optimal_support H hB (support c) hT (hFour (support c) hT) c hc j hj2 hj4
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
