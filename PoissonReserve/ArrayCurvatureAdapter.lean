module

public import PoissonReserve.ArrayCurvatureProfile


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def conditionalHessianMatrix (m : ℝ) (R : ι → ι → ℝ) (p : ι → ℝ) :
    Option ι → Option ι → ℝ
  | none, none => m * (m - 1)
  | none, some e => (m - 1) * p e
  | some e, none => (m - 1) * p e
  | some e, some f => if e = f then 0 else R e f * p e * p f

theorem conditionalHessianMatrix_quadratic (m : ℝ) (R : ι → ι → ℝ)
    (p : ι → ℝ) (v : Option ι → ℝ) :
    realQuadraticForm (conditionalHessianMatrix m R p) v =
      R017.conditionalHessianQuadratic m R p (v none) (fun e => v (some e)) := by
  unfold realQuadraticForm realBilinearForm
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, conditionalHessianMatrix, Finset.sum_add_distrib]
  have hleft : (∑ e, (m - 1) * p e * v none * v (some e)) =
      (m - 1) * v none * ∑ e, p e * v (some e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hright : (∑ e, (m - 1) * p e * v (some e) * v none) =
      (m - 1) * v none * ∑ e, p e * v (some e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hedge : (∑ e, ∑ f, (if e = f then 0 else R e f * p e * p f) *
      v (some e) * v (some f)) =
      R017.interactionForm (fun e f => if e = f then 0 else R e f)
        (fun e => p e * v (some e)) := by
    unfold R017.interactionForm
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    by_cases hef : e = f
    · simp [hef]
    · simp only [hef, ite_false]
      ring
  rw [hleft, hright, hedge]
  unfold R017.conditionalHessianQuadratic
  ring

theorem conditionalHessianMatrix_noPositivePlane (w : ι → ℝ) (R : ι → ι → ℝ)
    (θ m : ℝ) (hw : ∀ e, 0 < w e) (hR : ∀ e f, R e f = R f e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e, |R e f - 1| * (w f / w e)) ≤ θ)
    (hm : 0 < m) (hcard : (Fintype.card ι : ℝ) ≤ m * (1 - θ))
    (p : ι → ℝ) : HasNoPositivePlane (conditionalHessianMatrix m R p) := by
  intro x y hp
  apply R017.conditionalHessian_no_positive_plane w R θ m hw hR hrow hm hcard
    p (x none) (y none) (fun e => x (some e)) (fun e => y (some e))
  intro a b hab
  have h := hp a b hab
  rw [conditionalHessianMatrix_quadratic] at h
  exact h

end Matrix

section Array
variable {E : Type*} [Fintype E] [DecidableEq E]

def arrayConditionalMarginal (q : Finset E → ℝ) (A : Finset E) (e : Unpinned A) : ℝ :=
  q (insert e.val A) / q A

def arrayConditionalRatio (q : Finset E → ℝ) (A : Finset E) (e f : Unpinned A) : ℝ :=
  q (insert e.val (insert f.val A)) * q A /
    (q (insert e.val A) * q (insert f.val A))

omit [Fintype E] in
theorem arrayConditionalRatio_symmetric (q : Finset E → ℝ) (A : Finset E) :
    ∀ e f, arrayConditionalRatio q A e f = arrayConditionalRatio q A f e := by
  intro e f
  unfold arrayConditionalRatio
  rw [Finset.insert_comm e.val f.val, mul_comm (q (insert e.val A))]

omit [Fintype E] in
theorem rawConditionalHessian_normalized (q : Finset E → ℝ) (D : ℝ) (A : Finset E)
    (hq : 0 < q A) (hp : ∀ e : Unpinned A, 0 < q (insert e.val A)) :
    (fun i j => rawConditionalHessian q D A (pinEmbedding A i) (pinEmbedding A j)) =
      fun i j => q A * conditionalHessianMatrix (D - A.card)
        (arrayConditionalRatio q A) (arrayConditionalMarginal q A) i j := by
  have hq0 := ne_of_gt hq
  funext i j
  cases i with
  | none =>
      cases j with
      | none => simp [rawConditionalHessian, pinEmbedding, conditionalHessianMatrix]; ring
      | some f =>
          simp only [pinEmbedding, Option.map_none, Option.map_some, rawConditionalHessian,
            conditionalHessianMatrix, arrayPartial, f.property, ite_false, arrayConditionalMarginal]
          field_simp
  | some e =>
      cases j with
      | none =>
          simp only [pinEmbedding, Option.map_none, Option.map_some, rawConditionalHessian,
            conditionalHessianMatrix, arrayPartial, e.property, ite_false, arrayConditionalMarginal]
          field_simp
      | some f =>
          by_cases hef : e = f
          · subst f
            simp [pinEmbedding, rawConditionalHessian, conditionalHessianMatrix, arrayPartial]
          · have hval : e.val ≠ f.val := fun h => hef (Subtype.ext h)
            have he0 := ne_of_gt (hp e)
            have hf0 := ne_of_gt (hp f)
            simp only [pinEmbedding, Option.map_some, rawConditionalHessian,
              conditionalHessianMatrix, hef, ite_false, arrayConditionalRatio,
              arrayConditionalMarginal, arrayPartial, e.property, Finset.mem_insert,
              Ne.symm hval, f.property, or_self, ite_false]
            field_simp
            rw [Finset.insert_comm]

theorem rawConditionalHessian_of_budget (q : Finset E → ℝ) (D θ : ℝ) (A : Finset E)
    (w : Unpinned A → ℝ) (hq : 0 < q A)
    (hp : ∀ e : Unpinned A, 0 < q (insert e.val A))
    (hw : ∀ e, 0 < w e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e,
      |arrayConditionalRatio q A e f - 1| * (w f / w e)) ≤ θ)
    (hm : 0 < D - A.card)
    (hcard : (Fintype.card (Unpinned A) : ℝ) ≤ (D - A.card) * (1 - θ)) :
    HasNoPositivePlane (rawConditionalHessian q D A) := by
  apply (rawConditionalHessian_restriction_iff q D A).mp
  rw [rawConditionalHessian_normalized q D A hq hp]
  apply noPositivePlane_matrix_scale _ (q A) hq
  exact conditionalHessianMatrix_noPositivePlane w (arrayConditionalRatio q A)
    θ (D - A.card) hw (arrayConditionalRatio_symmetric q A) hrow hm hcard
    (arrayConditionalMarginal q A)

end Array
end PoissonReserve.R019
