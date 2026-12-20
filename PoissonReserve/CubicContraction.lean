module

public import PoissonReserve.ArrayCubicRestriction
public import PoissonReserve.CubicLocalGlobal


@[expose] public section

noncomputable section
open scoped BigOperators Topology
namespace PoissonReserve.R019
open R018
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem arrayContraction_hessian_condition (b : E → ℝ) (q : Finset E → ℝ)
    (D : ℝ) (K : ℕ) (hb : ∀ e, 0 < b e)
    (hq : PositiveArrayRank q (K + 1)) (hK : K + 1 ≤ Fintype.card E)
    (hD : (K : ℝ) + 3 ≤ D) (hcond : ArrayHessianCondition q D (K + 1)) :
    ArrayHessianCondition (arrayContraction b q) (D - 1) K := by
  intro A hA
  have hAc : (A.card : ℝ) ≤ K := by exact_mod_cast hA
  have hnonneg := restrictedCubicTensor_nonneg q D A
    (positiveArrayRank_nonneg q (K + 1) hq) (by linarith)
  have hfirst := restrictedCubicTensor_first q D A
  have hlast := restrictedCubicTensor_last q D A
  have hroot := restrictedCubicTensor_root_pos q D A K hq hA hD
  have hslices := restrictedCubicTensor_slices q D A K hA hD hcond
  let M : ℝ → Option (Unpinned A) → Option (Unpinned A) → ℝ := fun t =>
    tensorEvaluation (restrictedCubicTensor q D A) (pinEvaluationVector b A t)
  have hmcont : ∀ i j, Continuous (fun t => M t i j) :=
    fun i j => restrictedCubic_continuous b q D A i j
  have hmsym : ∀ t i j, M t i j = M t j i :=
    fun t => tensorEvaluation_symmetric _ _ hlast
  have hpos : ∀ t, 0 < t → ∀ i, 0 < pinEvaluationVector b A t i :=
    fun t ht => pinEvaluationVector_pos b A t hb ht
  have hplanes : ∀ t, 0 < t → HasNoPositivePlane (M t) := by
    intro t ht
    exact tensor_local_global_noPositivePlane _ _ none hnonneg hfirst hlast hroot (hpos t ht) hslices
  have hrpos : ∀ t, 0 < t → 0 < realQuadraticForm (M t) homogenizingAxis := by
    intro t ht
    rw [quadratic_homogenizingAxis]
    exact tensorEvaluation_star _ _ none hnonneg hroot (hpos t ht) none
  have hr0 : 0 < realQuadraticForm (M 0) homogenizingAxis := by
    change 0 < realQuadraticForm
      (tensorEvaluation (restrictedCubicTensor q D A) (pinEvaluationVector b A 0)) homogenizingAxis
    rw [restrictedCubic_at_zero, quadratic_homogenizingAxis]
    change 0 < (D - 1 - A.card) * (D - 1 - A.card - 1) * arrayContraction b q A
    have hq' := (arrayContraction_positive_rank b q K hb hq hK).1 A hA
    exact mul_pos (mul_pos (by linarith) (by linarith)) hq'
  have hboundary := noPositivePlane_continuous_boundary M hmcont hmsym
    homogenizingAxis hr0 hrpos hplanes
  apply (rawConditionalHessian_restriction_iff (arrayContraction b q) (D - 1) A).1
  change HasNoPositivePlane
    (tensorEvaluation (restrictedCubicTensor q D A) (pinEvaluationVector b A 0)) at hboundary
  rwa [restrictedCubic_at_zero] at hboundary

theorem arrayIterate_hessian_condition (b : E → ℝ) (q : Finset E → ℝ)
    (D : ℝ) (K k : ℕ) (hb : ∀ e, 0 < b e) (hq : PositiveArrayRank q K)
    (hK : K ≤ Fintype.card E) (hD : (K : ℝ) + 2 ≤ D)
    (hcond : ArrayHessianCondition q D K) (hk : k ≤ K) :
    ArrayHessianCondition (arrayIterate b q k) (D - (k : ℝ)) (K - k) := by
  induction k with
  | zero => simpa [arrayIterate] using hcond
  | succ k ih =>
      have hk' : k ≤ K := by omega
      have heq : K - k = (K - (k + 1)) + 1 := by omega
      have hp : PositiveArrayRank (arrayIterate b q k) ((K - (k + 1)) + 1) := by
        simpa only [heq] using arrayIterate_positive_rank b q K k hb hq hK hk'
      have hc : ArrayHessianCondition (arrayIterate b q k) (D - (k : ℝ))
          ((K - (k + 1)) + 1) := by
        simpa only [heq] using ih hk'
      have hdegree : ((K - (k + 1) : ℕ) : ℝ) + 3 ≤ D - (k : ℝ) := by
        rw [Nat.cast_sub (by omega : k + 1 ≤ K)]
        push_cast
        linarith
      have hnew := arrayContraction_hessian_condition b (arrayIterate b q k)
        (D - (k : ℝ)) (K - (k + 1)) hb hp (by omega) hdegree hc
      change ArrayHessianCondition (arrayContraction b (arrayIterate b q k))
        (D - ((k + 1 : ℕ) : ℝ)) (K - (k + 1))
      have hd : D - ((k + 1 : ℕ) : ℝ) = D - (k : ℝ) - 1 := by push_cast; ring
      rw [hd]
      exact hnew

end PoissonReserve.R019
