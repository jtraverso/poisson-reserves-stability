module

public import PoissonReserve.ConditionalArrayHessian
public import PoissonReserve.CubicBoundary
public import PoissonReserve.MatrixRestriction
public import PoissonReserve.CubicMatrixBridge


@[expose] public section

noncomputable section
open scoped BigOperators Topology
namespace PoissonReserve.R019
open R018
variable {E : Type*} [DecidableEq E]

abbrev Unpinned (A : Finset E) := {e : E // e ∉ A}

def pinEmbedding (A : Finset E) : Option (Unpinned A) → Option E :=
  Option.map Subtype.val

omit [DecidableEq E] in
theorem pinEmbedding_injective (A : Finset E) : Function.Injective (pinEmbedding A) := by
  intro i j h
  cases i <;> cases j <;> simp_all [pinEmbedding, Subtype.ext_iff]

def restrictedCubicTensor (q : Finset E → ℝ) (D : ℝ) (A : Finset E)
    (i j k : Option (Unpinned A)) : ℝ :=
  arrayCubicTensor q D A (pinEmbedding A i) (pinEmbedding A j) (pinEmbedding A k)

def pinEvaluationVector (b : E → ℝ) (A : Finset E) (t : ℝ) : Option (Unpinned A) → ℝ
  | none => t
  | some e => b e.val

theorem restrictedCubicTensor_first (q : Finset E → ℝ) (D : ℝ) (A : Finset E) :
    ∀ i j k, restrictedCubicTensor q D A i j k = restrictedCubicTensor q D A j i k :=
  fun i j k => arrayCubicTensor_first q D A (pinEmbedding A i) (pinEmbedding A j) (pinEmbedding A k)

theorem restrictedCubicTensor_last (q : Finset E → ℝ) (D : ℝ) (A : Finset E) :
    ∀ i j k, restrictedCubicTensor q D A i j k = restrictedCubicTensor q D A i k j :=
  fun i j k => arrayCubicTensor_last q D A (pinEmbedding A i) (pinEmbedding A j) (pinEmbedding A k)

theorem restrictedCubicTensor_nonneg (q : Finset E → ℝ) (D : ℝ) (A : Finset E)
    (hq : ∀ B, 0 ≤ q B) (hm : 2 ≤ D - A.card) :
    ∀ i j k, 0 ≤ restrictedCubicTensor q D A i j k :=
  fun i j k => arrayCubicTensor_nonneg q D A hq hm (pinEmbedding A i) (pinEmbedding A j) (pinEmbedding A k)

theorem restrictedCubicTensor_root_pos (q : Finset E → ℝ) (D : ℝ)
    (A : Finset E) (K : ℕ) (hq : PositiveArrayRank q (K + 1))
    (hA : A.card ≤ K) (hD : (K : ℝ) + 3 ≤ D) :
    ∀ i, 0 < restrictedCubicTensor q D A none none i := by
  have hAc : (A.card : ℝ) ≤ K := by exact_mod_cast hA
  have hm0 : 0 < D - A.card := by linarith
  have hm1 : 0 < D - A.card - 1 := by linarith
  have hm2 : 0 < D - A.card - 2 := by linarith
  intro i
  cases i with
  | none =>
      exact mul_pos (mul_pos (mul_pos hm0 hm1) hm2) (hq.1 A (by omega))
  | some e =>
      have hp : 0 < arrayPartial e.val q A := by
        rw [arrayPartial, ite_eq_right e.property]
        apply hq.1
        rw [Finset.card_insert_of_notMem e.property]
        omega
      exact mul_pos (mul_pos hm1 hm2) hp

omit [DecidableEq E] in
theorem pinEvaluationVector_pos (b : E → ℝ) (A : Finset E) (t : ℝ)
    (hb : ∀ e, 0 < b e) (ht : 0 < t) : ∀ i, 0 < pinEvaluationVector b A t i := by
  intro i
  cases i with
  | none => exact ht
  | some e => exact hb e.val

section Finite
variable [Fintype E]

def ArrayHessianCondition (q : Finset E → ℝ) (D : ℝ) (K : ℕ) : Prop :=
  ∀ A, A.card ≤ K → HasNoPositivePlane (rawConditionalHessian q D A)

theorem rawConditionalHessian_restriction_iff (q : Finset E → ℝ) (D : ℝ) (A : Finset E) :
    HasNoPositivePlane (fun i j => rawConditionalHessian q D A
      (pinEmbedding A i) (pinEmbedding A j)) ↔ HasNoPositivePlane (rawConditionalHessian q D A) := by
  apply noPositivePlane_restriction_iff _ (pinEmbedding A) (pinEmbedding_injective A)
  intro i j hz
  have hleft : ∀ i j, (¬ ∃ a, pinEmbedding A a = i) → rawConditionalHessian q D A i j = 0 := by
    intro i j hi
    cases i with
    | none => exact False.elim (hi ⟨none, rfl⟩)
    | some e =>
        have he : e ∈ A := by
          by_contra he
          exact hi ⟨some ⟨e, he⟩, rfl⟩
        exact rawConditionalHessian_pinned q D A e he j
  rcases hz with hi | hj
  · exact hleft i j hi
  · rw [rawConditionalHessian_symmetric q D A i j]
    exact hleft j i hj

theorem restrictedCubicTensor_slices (q : Finset E → ℝ) (D : ℝ)
    (A : Finset E) (K : ℕ) (hA : A.card ≤ K) (hD : (K : ℝ) + 3 ≤ D)
    (hcond : ArrayHessianCondition q D (K + 1)) :
    ∀ i, HasNoPositivePlane (restrictedCubicTensor q D A i) := by
  have hAc : (A.card : ℝ) ≤ K := by exact_mod_cast hA
  have hm2 : 0 < D - A.card - 2 := by linarith
  intro i
  cases i with
  | none =>
      have hp := noPositivePlane_coordinate_pullback (rawConditionalHessian q D A)
        (pinEmbedding A) (hcond A (by omega))
      have hs := noPositivePlane_matrix_scale _ (D - A.card - 2) hm2 hp
      have heq : restrictedCubicTensor q D A none = fun i j =>
          (D - A.card - 2) * rawConditionalHessian q D A (pinEmbedding A i) (pinEmbedding A j) := by
        funext i j
        exact arrayCubicTensor_root_slice q D A _ _
      rw [heq]
      exact hs
  | some e =>
      have hc : (insert e.val A).card ≤ K + 1 := by
        rw [Finset.card_insert_of_notMem e.property]
        omega
      have hp := noPositivePlane_coordinate_pullback (rawConditionalHessian q D (insert e.val A))
        (pinEmbedding A) (hcond _ hc)
      have heq : restrictedCubicTensor q D A (some e) = fun i j =>
          rawConditionalHessian q D (insert e.val A) (pinEmbedding A i) (pinEmbedding A j) := by
        funext i j
        exact arrayCubicTensor_leaf_slice q D A e.val e.property _ _
      rw [heq]
      exact hp

theorem sum_unpinned_eq_sum (A : Finset E) (f : E → ℝ)
    (hf : ∀ e ∈ A, f e = 0) : (∑ e : Unpinned A, f e.val) = ∑ e, f e := by
  rw [← Finset.sum_subtype (Finset.univ \ A) (by intro e; simp)]
  apply Finset.sum_subset Finset.sdiff_subset
  intro e _ he
  exact hf e (by simpa using he)

theorem restrictedCubic_at_zero (b : E → ℝ) (q : Finset E → ℝ) (D : ℝ)
    (A : Finset E) :
    tensorEvaluation (restrictedCubicTensor q D A) (pinEvaluationVector b A 0) =
      fun i j => rawConditionalHessian (arrayContraction b q) (D - 1) A
        (pinEmbedding A i) (pinEmbedding A j) := by
  funext i j
  unfold tensorEvaluation
  rw [Fintype.sum_option]
  simp only [pinEvaluationVector, zero_mul, zero_add]
  change (∑ e : Unpinned A, b e.val *
    arrayCubicTensor q D A (some e.val) (pinEmbedding A i) (pinEmbedding A j)) = _
  rw [sum_unpinned_eq_sum A
    (fun e => b e * arrayCubicTensor q D A (some e) (pinEmbedding A i) (pinEmbedding A j))
    (by intro e he; rw [arrayCubicTensor_pinned q D A e he]; ring)]
  exact (rawConditionalHessian_contraction b q D A _ _).symm

theorem restrictedCubic_continuous (b : E → ℝ) (q : Finset E → ℝ) (D : ℝ)
    (A : Finset E) (i j : Option (Unpinned A)) :
    Continuous (fun t => tensorEvaluation (restrictedCubicTensor q D A)
      (pinEvaluationVector b A t) i j) := by
  unfold tensorEvaluation
  apply continuous_finsetSum
  intro k _
  cases k with
  | none =>
      change Continuous (fun t : ℝ => t * restrictedCubicTensor q D A none i j)
      exact continuous_id.mul continuous_const
  | some e =>
      change Continuous (fun _ : ℝ => b e.val * restrictedCubicTensor q D A (some e) i j)
      exact continuous_const

end Finite
end PoissonReserve.R019
