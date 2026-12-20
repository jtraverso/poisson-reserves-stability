module

public import PoissonReserve.PositiveBankPolynomial
public import PoissonReserve.CoordinateProducts


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
variable {E R : Type*} [DecidableEq E] [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
theorem product_split_subset (S T : Finset E) (hT : T ⊆ S) (x y : E → ℝ) :
    (∏ e ∈ S, if e ∈ T then y e else x e) =
      (∏ e ∈ T, y e) * ∏ e ∈ S \ T, x e := by
  rw [Finset.prod_ite]
  have hf : S.filter (fun e => e ∈ T) = T := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨hT h,h⟩⟩
  rw [hf]
  have hg : S.filter (fun e => e ∉ T) = S \ T := by ext e; simp
  rw [hg]

theorem coordinate_mixed_product (row : E → R) (S T : Finset E) (hT : T ⊆ S)
    (hinj : Set.InjOn row (↑S : Set E)) (x y : E → Bool → ℝ) :
    (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      (∏ e ∈ T, y e (η (row e))) * ∏ e ∈ S \ T, x e (η (row e))) =
    (∏ e ∈ T, ∑ a : Bool, (1/2 : ℝ)*y e a) *
      ∏ e ∈ S \ T, ∑ a : Bool, (1/2 : ℝ)*x e a := by
  have hh := uniform_coordinate_product row S hinj (fun e a => if e ∈ T then y e a else x e a)
  simp_rw [product_split_subset S T hT] at hh
  have hm : ∀ e, (∑ a : Bool, (1/2 : ℝ)*(if e ∈ T then y e a else x e a)) =
      if e ∈ T then (∑ a : Bool, (1/2 : ℝ)*y e a) else (∑ a : Bool, (1/2 : ℝ)*x e a) := by
    intro e
    by_cases he : e ∈ T <;> simp [he]
  simp_rw [hm,product_split_subset S T hT] at hh
  simpa only [mul_assoc] using hh

theorem subsetTransform_uniform_average (c : ℕ → ℝ) (row : E → R) (S : Finset E)
    (hinj : Set.InjOn row (↑S : Set E)) (x y : E → Bool → ℝ) (r : ℕ) :
    (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      subsetTransform c (fun e => x e (η (row e))) (fun e => y e (η (row e))) S r) =
    subsetTransform c (fun e => ∑ a : Bool, (1/2 : ℝ)*x e a)
      (fun e => ∑ a : Bool, (1/2 : ℝ)*y e a) S r := by
  unfold subsetTransform
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  rw [mul_assoc, ← coordinate_mixed_product row S T (Finset.mem_powerset.mp hT) hinj x y,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  ring

omit [Fintype R] [DecidableEq R] in
theorem subsetTransform_scale (c : ℕ → ℝ) (x y : E → ℝ) (S : Finset E) (r : ℕ) (a : ℝ) :
    subsetTransform c (fun e => a*x e) (fun e => a*y e) S r =
      a^S.card * subsetTransform c x y S r := by
  unfold subsetTransform
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hc : T.card+(S \ T).card = S.card := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hT)
    omega
  simp only [Finset.prod_mul_distrib,Finset.prod_const]
  rw [← hc,pow_add]
  ring

end PoissonReserve.R019
