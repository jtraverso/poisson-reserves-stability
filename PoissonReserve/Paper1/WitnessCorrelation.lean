module

public import PoissonReserve.Paper1.WitnessP8Aux
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Positive pair correlation in the degree-two witness (manuscript §1.1)

* `two_coeff_le_of_neg_pairs` (general): if a finite law satisfies
  `P(e, f ∈ M) ≤ p_e p_f` for all distinct `e, f` of a set `F` with `|F| = n > 0`, and the
  nonnegative load `w` vanishes off `F`, then `2 J_2(w) ≤ Λ(w)² (1 - 1/n)`
  (Cauchy–Schwarz: `∑ x_e² ≥ (∑ x_e)²/n` with `x_e = p_e w_e`).
* `witness_positive_pair`: on the witness network of Theorem 3.2 (`WitnessP8.wNet`), the
  auxiliary law `V_1` has the two selected outputs `wEdge 0 = (block 0, slot 0, column 0)` and
  `wEdge 2 = (block 0, slot 2, column 1)` of block `0` positively correlated:
  `P(e, f ∈ V_1) = (3/2) p_e p_f > p_e p_f`, i.e. the deficit-matrix entry is `-1/2`.
* `witness_not_negatively_correlated`: hence `V_1` does not satisfy the hypothesis of the general
  lemma on the sixteen-edge support; `witness_not_negatively_correlated'` derives the same from
  `2 J_2 = Λ² (1 - 29/2212)` and `29/2212 < 1/16`.
-/

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.WitnessCorrelation
open PoissonReserve.Paper1 PoissonReserve.Paper1.WitnessP8 R019 R018

/-! ## (a) The general lemma -/

section General
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **Negative pair correlation caps the degree-two coefficient.** -/
theorem two_coeff_le_of_neg_pairs (μ : Ω → ℝ) (M : Ω → Finset ι) (F : Finset ι)
    (hF : 0 < F.card)
    (hneg : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      inclusionMass μ M {e, f} ≤ marginalMass μ M e * marginalMass μ M f)
    (w : ι → ℝ) (hw : ∀ e, 0 ≤ w e) (hsupp : ∀ e, e ∉ F → w e = 0) :
    2 * (generatingPolynomial μ M w).coeff 2 ≤
      lawIntensity μ M w ^ 2 * (1 - 1 / (F.card : ℝ)) := by
  set x : ι → ℝ := fun e => marginalMass μ M e * w e with hx
  have hxF : ∀ e, e ∉ F → x e = 0 := fun e he => by simp [hx, hsupp e he]
  -- termwise comparison
  have hterm : ∀ e f, (if e = f then 0 else inclusionMass μ M {e, f} * (w e * w f)) ≤
      (if e = f then 0 else x e * x f) := by
    intro e f
    by_cases hef : e = f
    · simp [hef]
    · simp only [hef, ↓reduceIte, hx]
      by_cases he : e ∈ F
      · by_cases hf : f ∈ F
        · have h1 := hneg e he f hf hef
          have h2 : 0 ≤ w e * w f := mul_nonneg (hw e) (hw f)
          nlinarith [mul_le_mul_of_nonneg_right h1 h2]
        · simp [hsupp f hf]
      · simp [hsupp e he]
  have hsum : 2 * (generatingPolynomial μ M w).coeff 2 ≤
      ∑ e, ∑ f, (if e = f then 0 else x e * x f) := by
    rw [coeff_two_pairs]
    have := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
      Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => hterm e f
    linarith
  -- the off-diagonal sum
  have hoff : ∑ e, ∑ f, (if e = f then 0 else x e * x f) =
      (∑ e, x e) ^ 2 - ∑ e, x e ^ 2 := by
    have : ∀ e, ∑ f, (if e = f then 0 else x e * x f) = x e * ∑ f, x f - x e ^ 2 := by
      intro e
      have h1 : ∑ f, (if e = f then 0 else x e * x f) =
          ∑ f, x e * x f - ∑ f, (if e = f then x e * x f else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro f _
        split_ifs <;> ring
      rw [h1, Finset.sum_ite_eq, ← Finset.mul_sum]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  -- Cauchy–Schwarz on `F`
  have hsF : ∑ e, x e = ∑ e ∈ F, x e :=
    (Finset.sum_subset (Finset.subset_univ F) (fun e _ he => hxF e he)).symm
  have hsF2 : ∑ e, x e ^ 2 = ∑ e ∈ F, x e ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ F) (fun e _ he => by simp [hxF e he])).symm
  have hCS : (∑ e ∈ F, x e) ^ 2 ≤ (F.card : ℝ) * ∑ e ∈ F, x e ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hn : (0 : ℝ) < F.card := by exact_mod_cast hF
  have hΛ : lawIntensity μ M w = ∑ e, x e := rfl
  rw [hΛ]
  have hq : (∑ e, x e) ^ 2 / (F.card : ℝ) ≤ ∑ e, x e ^ 2 := by
    rw [div_le_iff₀ hn, hsF, hsF2]; linarith
  have e1 : (∑ e, x e) ^ 2 * (1 - 1 / (F.card : ℝ)) =
      (∑ e, x e) ^ 2 - (∑ e, x e) ^ 2 / (F.card : ℝ) := by ring
  rw [e1]
  linarith [hsum, hoff]

end General

/-! ## (b) A positively correlated pair of the witness -/

theorem rhoR_zero_two : rhoR 0 2 = 3 / 2 := by
  have h : rhoK ℚ 0 2 = 3 / 2 := by decide +kernel
  rw [← rhoK_cast, h]; norm_num

theorem witness_marginal (e : WE) :
    marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
      (physicalOutput wNet.toPhysicalIncidence) e = 2 / 9 := by
  rw [physical_marginal]; norm_num

/-- The two selected outputs of block `0` of the witness. -/
theorem wEdge_zero : wEdge 0 = ((0 : Fin 8), (0 : Fin 3), (0 : Fin 2)) := by decide +kernel
theorem wEdge_two : wEdge 2 = ((0 : Fin 8), (2 : Fin 3), (1 : Fin 2)) := by decide +kernel

/-- **(b)** `P(e, f ∈ V_1) = (3/2) p_e p_f` for `e = wEdge 0`, `f = wEdge 2`. -/
theorem witness_pair_exact :
    inclusionMass (physicalWeight wNet.toPhysicalIncidence 1)
      (physicalOutput wNet.toPhysicalIncidence) {wEdge 0, wEdge 2} =
      3 / 2 * (marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
        (physicalOutput wNet.toPhysicalIncidence) (wEdge 0) *
       marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
        (physicalOutput wNet.toPhysicalIncidence) (wEdge 2)) := by
  rw [aux_pair_inclusion 0 2 (by decide), rhoR_zero_two, witness_marginal, witness_marginal]
  norm_num

/-- **(b)** A pair of distinct support edges with `P(e, f ∈ V_1) > p_e p_f`. -/
theorem witness_positive_pair :
    ∃ e ∈ wSupport, ∃ f ∈ wSupport, e ≠ f ∧
      marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
          (physicalOutput wNet.toPhysicalIncidence) e *
        marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
          (physicalOutput wNet.toPhysicalIncidence) f <
      inclusionMass (physicalWeight wNet.toPhysicalIncidence 1)
        (physicalOutput wNet.toPhysicalIncidence) {e, f} := by
  refine ⟨wEdge 0, (mem_wSupport _).2 ⟨0, rfl⟩, wEdge 2, (mem_wSupport _).2 ⟨2, rfl⟩,
    fun h => absurd (wEdge_injective h) (by decide), ?_⟩
  rw [witness_pair_exact, witness_marginal, witness_marginal]
  norm_num

/-- The normalized deficit-matrix entry `1 - q_{ef}/(p_e p_f)` of this pair is `-1/2`. -/
theorem witness_deficit_entry :
    1 - inclusionMass (physicalWeight wNet.toPhysicalIncidence 1)
        (physicalOutput wNet.toPhysicalIncidence) {wEdge 0, wEdge 2} /
      (marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
          (physicalOutput wNet.toPhysicalIncidence) (wEdge 0) *
        marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
          (physicalOutput wNet.toPhysicalIncidence) (wEdge 2)) = -1 / 2 := by
  rw [witness_pair_exact, witness_marginal, witness_marginal]
  norm_num

/-! ## (c) The hypothesis of (a) fails for `V_1` on the witness support -/

theorem card_wSupport : wSupport.card = 16 := by
  simp [wSupport]

/-- **(c)** `V_1` is not pairwise negatively correlated on the sixteen-edge support. -/
theorem witness_not_negatively_correlated :
    ¬ ∀ e ∈ wSupport, ∀ f ∈ wSupport, e ≠ f →
      inclusionMass (physicalWeight wNet.toPhysicalIncidence 1)
          (physicalOutput wNet.toPhysicalIncidence) {e, f} ≤
        marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
            (physicalOutput wNet.toPhysicalIncidence) e *
          marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
            (physicalOutput wNet.toPhysicalIncidence) f := by
  intro h
  obtain ⟨e, he, f, hf, hef, hlt⟩ := witness_positive_pair
  exact absurd (h e he f hf hef) (not_le.2 hlt)

/-- **(c), via the degree-two coefficient.** Under the hypothesis of (a), `2 J_2 ≤ Λ² (1 - 1/16)`
at the witness load, whereas `2 J_2 = Λ² (1 - 29/2212)` and `29/2212 < 1/16`. -/
theorem witness_not_negatively_correlated' :
    ¬ ∀ e ∈ wSupport, ∀ f ∈ wSupport, e ≠ f →
      inclusionMass (physicalWeight wNet.toPhysicalIncidence 1)
          (physicalOutput wNet.toPhysicalIncidence) {e, f} ≤
        marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
            (physicalOutput wNet.toPhysicalIncidence) e *
          marginalMass (physicalWeight wNet.toPhysicalIncidence 1)
            (physicalOutput wNet.toPhysicalIncidence) f := by
  intro h
  have hle := two_coeff_le_of_neg_pairs _ _ wSupport (by rw [card_wSupport]; norm_num) h
    wLoad wLoad_nonneg wLoad_off
  rw [aux_degree_two_exact, card_wSupport, aux_intensity] at hle
  norm_num at hle

theorem gap_lt_inv16 : (29 / 2212 : ℝ) < 1 / 16 := by norm_num

theorem witness_gap_eq : (1 : ℝ) - (58 / 553) / 8 = 1 - 29 / 2212 := by norm_num

end PoissonReserve.Paper1.WitnessCorrelation
