module

public import PoissonReserve.ConditionalArrayHessian
public import PoissonReserve.CubicBoundary


@[expose] public section

noncomputable section
open scoped BigOperators Topology
namespace PoissonReserve.R019
open R018
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem rawConditionalHessian_mixed_coefficient (b : E → ℝ) (q : Finset E → ℝ)
    (D : ℝ) (A : Finset E) :
    realBilinearForm (rawConditionalHessian q D A) homogenizingAxis (activityAxis b) =
      (D - A.card - 1) * arrayContraction b q A := by
  rw [bilinear_homogenizing_activity, arrayContraction_eq_partials, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [rawConditionalHessian]
  ring

theorem rawConditionalHessian_second_coefficient (b : E → ℝ) (q : Finset E → ℝ)
    (D : ℝ) (A : Finset E) :
    realQuadraticForm (rawConditionalHessian q D A) (activityAxis b) =
      arrayContraction b (arrayContraction b q) A := by
  rw [quadratic_activity, arrayContraction_eq_partials]
  simp only [rawConditionalHessian, arrayPartial_contraction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

theorem rawConditionalHessian_coefficient_recurrence (b : E → ℝ) (q : Finset E → ℝ)
    (D : ℝ) (hD : 1 < D) (hq : 0 < q ∅)
    (hplane : HasNoPositivePlane (rawConditionalHessian q D ∅)) :
    q ∅ * arrayContraction b (arrayContraction b q) ∅ ≤
      ((D - 1) / D) * (arrayContraction b q ∅) ^ 2 := by
  have hr : 0 < realQuadraticForm (rawConditionalHessian q D ∅) homogenizingAxis := by
    rw [quadratic_homogenizingAxis]
    simp only [rawConditionalHessian, Finset.card_empty, Nat.cast_zero, sub_zero]
    exact mul_pos (mul_pos (by linarith) (by linarith)) hq
  have h := reverse_cauchy_of_noPositivePlane (rawConditionalHessian q D ∅)
    (rawConditionalHessian_symmetric q D ∅) hplane
    homogenizingAxis (activityAxis b) hr
  rw [quadratic_homogenizingAxis, rawConditionalHessian_second_coefficient,
    rawConditionalHessian_mixed_coefficient] at h
  simp only [rawConditionalHessian, Finset.card_empty, Nat.cast_zero, sub_zero] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by linarith : 0 < D)).2
  apply le_of_mul_le_mul_right (a := D - 1) _ (by linarith : 0 < D - 1)
  convert h using 1 <;> ring

theorem arrayCoefficient_positive (b : E → ℝ) (q : Finset E → ℝ)
    (K j : ℕ) (hb : ∀ e, 0 < b e) (hq : PositiveArrayRank q K)
    (hK : K ≤ Fintype.card E) (hj : j ≤ K) : 0 < arrayCoefficient q b j := by
  have hp := (arrayIterate_positive_rank b q K j hb hq hK hj).1 ∅ (by simp)
  rw [arrayIterate_empty_factorial] at hp
  exact pos_of_mul_pos_right hp (Nat.cast_nonneg _)

omit [DecidableEq E] in
theorem arrayCoefficient_zero_above_rank (q : Finset E → ℝ) (b : E → ℝ)
    (K j : ℕ) (hq : PositiveArrayRank q K) (hj : K < j) : arrayCoefficient q b j = 0 := by
  unfold arrayCoefficient
  apply Finset.sum_eq_zero
  intro A _
  by_cases hA : A.card = j
  · have hz := hq.2 A (by omega)
    simp [hA, hz]
  · simp [hA]

omit [DecidableEq E] in
theorem arrayCoefficient_continuous_perturbation (q : Finset E → ℝ) (b : E → ℝ) (j : ℕ) :
    Continuous (fun t : ℝ => arrayCoefficient q (fun e => b e + t) j) := by
  unfold arrayCoefficient
  apply continuous_finsetSum
  intro A _
  by_cases hA : A.card = j
  · simp only [hA, ite_true]
    apply Continuous.mul continuous_const
    apply continuous_finsetProd
    intro e _
    exact continuous_const.add continuous_id
  · simp only [hA, ite_false]
    exact continuous_const

end PoissonReserve.R019
