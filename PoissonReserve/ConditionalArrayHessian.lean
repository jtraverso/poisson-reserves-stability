module

public import PoissonReserve.CoefficientArrays
public import PoissonReserve.ReverseCauchy


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
variable {E : Type*} [DecidableEq E]

def arrayPartial (e : E) (q : Finset E → ℝ) (A : Finset E) : ℝ :=
  if e ∈ A then 0 else q (insert e A)

theorem arrayPartial_comm (e f : E) (q : Finset E → ℝ) :
    arrayPartial e (arrayPartial f q) = arrayPartial f (arrayPartial e q) := by
  funext A
  unfold arrayPartial
  by_cases hef : e = f
  · subst f
    rfl
  · have hfe : f ≠ e := Ne.symm hef
    by_cases he : e ∈ A <;> by_cases hf : f ∈ A
    all_goals simp_all only [Finset.mem_insert, ite_true, ite_false, or_false,
      or_true]
    rw [Finset.insert_comm]

theorem arrayPartial_repeat (e : E) (q : Finset E → ℝ) :
    arrayPartial e (arrayPartial e q) = 0 := by
  funext A
  by_cases he : e ∈ A <;> simp [arrayPartial, he]

theorem arrayPartial_mul (e : E) (c : ℝ) (q : Finset E → ℝ) :
    arrayPartial e (fun A => c * q A) = fun A => c * arrayPartial e q A := by
  funext A
  by_cases he : e ∈ A <;> simp [arrayPartial, he]

def rawConditionalHessian (q : Finset E → ℝ) (D : ℝ) (A : Finset E) :
    Option E → Option E → ℝ
  | none, none => (D - A.card) * (D - A.card - 1) * q A
  | none, some e => (D - A.card - 1) * arrayPartial e q A
  | some e, none => (D - A.card - 1) * arrayPartial e q A
  | some e, some f => arrayPartial e (arrayPartial f q) A

def arrayCubicTensor (q : Finset E → ℝ) (D : ℝ) (A : Finset E) :
    Option E → Option E → Option E → ℝ
  | none, none, none =>
      (D - A.card) * (D - A.card - 1) * (D - A.card - 2) * q A
  | none, none, some e => (D - A.card - 1) * (D - A.card - 2) * arrayPartial e q A
  | none, some e, none => (D - A.card - 1) * (D - A.card - 2) * arrayPartial e q A
  | some e, none, none => (D - A.card - 1) * (D - A.card - 2) * arrayPartial e q A
  | none, some e, some f => (D - A.card - 2) * arrayPartial e (arrayPartial f q) A
  | some e, none, some f => (D - A.card - 2) * arrayPartial e (arrayPartial f q) A
  | some e, some f, none => (D - A.card - 2) * arrayPartial e (arrayPartial f q) A
  | some e, some f, some g => arrayPartial e (arrayPartial f (arrayPartial g q)) A

theorem rawConditionalHessian_symmetric (q : Finset E → ℝ) (D : ℝ) (A : Finset E) :
    ∀ i j, rawConditionalHessian q D A i j = rawConditionalHessian q D A j i := by
  intro i j
  cases i <;> cases j <;> simp only [rawConditionalHessian]
  exact congrFun (arrayPartial_comm _ _ q) A

theorem arrayCubicTensor_first (q : Finset E → ℝ) (D : ℝ) (A : Finset E) :
    ∀ i j k, arrayCubicTensor q D A i j k = arrayCubicTensor q D A j i k := by
  intro i j k
  cases i <;> cases j <;> cases k <;> simp only [arrayCubicTensor]
  · rw [arrayPartial_comm]
  · rw [arrayPartial_comm]

theorem arrayCubicTensor_last (q : Finset E → ℝ) (D : ℝ) (A : Finset E) :
    ∀ i j k, arrayCubicTensor q D A i j k = arrayCubicTensor q D A i k j := by
  intro i j k
  cases i with
  | none =>
      cases j <;> cases k <;> simp only [arrayCubicTensor]
      rw [arrayPartial_comm]
  | some e =>
      cases j with
      | none => cases k <;> rfl
      | some f =>
          cases k with
          | none => rfl
          | some g =>
              simp only [arrayCubicTensor]
              rw [arrayPartial_comm f g]

theorem arrayCubicTensor_root_slice (q : Finset E → ℝ) (D : ℝ) (A : Finset E) :
    ∀ i j, arrayCubicTensor q D A none i j =
      (D - A.card - 2) * rawConditionalHessian q D A i j := by
  intro i j
  cases i <;> cases j <;> simp only [arrayCubicTensor, rawConditionalHessian] <;> ring

theorem arrayCubicTensor_leaf_slice (q : Finset E → ℝ) (D : ℝ)
    (A : Finset E) (e : E) (he : e ∉ A) :
    ∀ i j, arrayCubicTensor q D A (some e) i j =
      rawConditionalHessian q D (insert e A) i j := by
  intro i j
  have hcard : ((insert e A).card : ℝ) = (A.card : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem he]
    push_cast
    rfl
  cases i <;> cases j
  all_goals simp only [arrayCubicTensor, rawConditionalHessian, hcard, arrayPartial,
    he, ite_false]
  all_goals ring

theorem arrayPartial_nonneg (q : Finset E → ℝ) (hq : ∀ A, 0 ≤ q A) (e : E) :
    ∀ A, 0 ≤ arrayPartial e q A := by
  intro A
  unfold arrayPartial
  split_ifs
  · exact le_refl 0
  · exact hq _

theorem arrayCubicTensor_nonneg (q : Finset E → ℝ) (D : ℝ)
    (A : Finset E) (hq : ∀ B, 0 ≤ q B) (hm : 2 ≤ D - A.card) :
    ∀ i j k, 0 ≤ arrayCubicTensor q D A i j k := by
  have hm0 : 0 ≤ D - A.card := by linarith
  have hm1 : 0 ≤ D - A.card - 1 := by linarith
  have hm2 : 0 ≤ D - A.card - 2 := by linarith
  intro i j k
  cases i <;> cases j <;> cases k
  all_goals simp only [arrayCubicTensor]
  · exact mul_nonneg (mul_nonneg (mul_nonneg hm0 hm1) hm2) (hq A)
  · exact mul_nonneg (mul_nonneg hm1 hm2) (arrayPartial_nonneg q hq _ A)
  · exact mul_nonneg (mul_nonneg hm1 hm2) (arrayPartial_nonneg q hq _ A)
  · exact mul_nonneg hm2 (arrayPartial_nonneg _ (arrayPartial_nonneg q hq _) _ A)
  · exact mul_nonneg (mul_nonneg hm1 hm2) (arrayPartial_nonneg q hq _ A)
  · exact mul_nonneg hm2 (arrayPartial_nonneg _ (arrayPartial_nonneg q hq _) _ A)
  · exact mul_nonneg hm2 (arrayPartial_nonneg _ (arrayPartial_nonneg q hq _) _ A)
  · exact arrayPartial_nonneg _ (arrayPartial_nonneg _ (arrayPartial_nonneg q hq _) _) _ A

section Finite
variable [Fintype E]

def homogenizingAxis : Option E → ℝ
  | none => 1
  | some _ => 0

def activityAxis (b : E → ℝ) : Option E → ℝ
  | none => 0
  | some e => b e

omit [DecidableEq E] in
theorem quadratic_homogenizingAxis (M : Option E → Option E → ℝ) :
    R018.realQuadraticForm M (homogenizingAxis (E := E)) = M none none := by
  simp [R018.realQuadraticForm, R018.realBilinearForm, homogenizingAxis, Fintype.sum_option]

omit [DecidableEq E] in
theorem bilinear_homogenizing_activity (M : Option E → Option E → ℝ) (b : E → ℝ) :
    R018.realBilinearForm M (homogenizingAxis (E := E)) (activityAxis b) =
      ∑ e, M none (some e) * b e := by
  simp [R018.realBilinearForm, homogenizingAxis, activityAxis, Fintype.sum_option]

omit [DecidableEq E] in
theorem quadratic_activity (M : Option E → Option E → ℝ) (b : E → ℝ) :
    R018.realQuadraticForm M (activityAxis b) =
      ∑ e, ∑ f, M (some e) (some f) * b e * b f := by
  simp [R018.realQuadraticForm, R018.realBilinearForm, activityAxis, Fintype.sum_option]

omit [Fintype E] in
theorem rawConditionalHessian_pinned (q : Finset E → ℝ) (D : ℝ)
    (A : Finset E) (e : E) (he : e ∈ A) (j : Option E) :
    rawConditionalHessian q D A (some e) j = 0 := by
  cases j <;> simp [rawConditionalHessian, arrayPartial, he]

omit [Fintype E] in
theorem arrayCubicTensor_pinned (q : Finset E → ℝ) (D : ℝ)
    (A : Finset E) (e : E) (he : e ∈ A) (i j : Option E) :
    arrayCubicTensor q D A (some e) i j = 0 := by
  cases i <;> cases j <;> simp [arrayCubicTensor, arrayPartial, he]

theorem arrayContraction_eq_partials (b : E → ℝ) (q : Finset E → ℝ) (A : Finset E) :
    arrayContraction b q A = ∑ e, b e * arrayPartial e q A := by
  unfold arrayContraction
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ A <;> simp [arrayPartial, he]

theorem arrayPartial_contraction (b : E → ℝ) (q : Finset E → ℝ) (e : E) :
    arrayPartial e (arrayContraction b q) =
      fun A => ∑ f, b f * arrayPartial e (arrayPartial f q) A := by
  funext A
  by_cases he : e ∈ A
  · simp [arrayPartial, he]
  · simp only [arrayPartial, he, ite_false, arrayContraction_eq_partials]

omit [Fintype E] in
theorem arrayPartial_sum {ι : Type*} [Fintype ι]
    (q : ι → Finset E → ℝ) (e : E) :
    arrayPartial e (fun A => ∑ i, q i A) = fun A => ∑ i, arrayPartial e (q i) A := by
  funext A
  by_cases he : e ∈ A <;> simp [arrayPartial, he]

theorem rawConditionalHessian_contraction (b : E → ℝ) (q : Finset E → ℝ)
    (D : ℝ) (A : Finset E) :
    ∀ i j, rawConditionalHessian (arrayContraction b q) (D - 1) A i j =
      ∑ e, b e * arrayCubicTensor q D A (some e) i j := by
  intro i j
  cases i with
  | none =>
      cases j with
      | none =>
          simp only [rawConditionalHessian, arrayCubicTensor, arrayContraction_eq_partials,
            Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          ring
      | some f =>
          simp only [rawConditionalHessian, arrayCubicTensor, arrayPartial_contraction,
            Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          rw [arrayPartial_comm f e]
          ring
  | some f =>
      cases j with
      | none =>
          simp only [rawConditionalHessian, arrayCubicTensor, arrayPartial_contraction,
            Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          rw [arrayPartial_comm f e]
          ring
      | some g =>
          simp only [rawConditionalHessian, arrayCubicTensor, arrayPartial_contraction,
            arrayPartial_sum, arrayPartial_mul]
          apply Finset.sum_congr rfl
          intro e _
          rw [arrayPartial_comm g e, arrayPartial_comm f e]

end Finite
end PoissonReserve.R019
