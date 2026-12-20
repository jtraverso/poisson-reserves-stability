module

public import PoissonReserve.IndependentMoments
public import PoissonReserve.RedirectionLaw


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq R]

/-- Exact product expectation on any injective family of requested coordinates. -/
theorem coordinate_product_average (w : R→Z→ℝ) (row : E→R) (A : Finset E)
    (hinj : Set.InjOn row (↑A : Set E)) (hw : ∀r,∑z,w r z=1) (f : E→Z→ℝ) :
    (∑x : R→Z,productChoiceWeight w x * ∏e∈A,f e (x (row e))) =
      ∏e∈A,∑z,w (row e) z*f e z := by
  classical
  let F : R→Z→ℝ := fun r z => if hr : ∃e∈A,row e=r then f (Classical.choose hr) z else 1
  have hFrow (e : E) (he : e∈A) (z : Z) : F (row e) z=f e z := by
    have hex : ∃e'∈A,row e'=row e := ⟨e,he,rfl⟩
    simp only [F,dite_eq_left hex]
    have hc := Classical.choose_spec hex
    rw [hinj hc.1 he hc.2]
  have hFoff (r : R) (hr : r∉A.image row) (z : Z) : F r z=1 := by
    have hn : ¬∃e∈A,row e=r := by
      rintro ⟨e,he,her⟩
      exact hr (Finset.mem_image.mpr ⟨e,he,her⟩)
    simp only [F,dite_eq_right hn]
  have hprod (g : R→ℝ) (hg : ∀r,r∉A.image row→g r=1) :
      (∏r,g r)=∏e∈A,g (row e) := by
    calc
      _ = ∏r∈A.image row,g r := (Finset.prod_subset (Finset.subset_univ _)
        (fun r _ hr => hg r hr)).symm
      _ = _ := Finset.prod_image hinj
  have hpoint (x : R→Z) : (∏r,F r (x r))=∏e∈A,f e (x (row e)) := by
    rw [hprod _ (fun r hr => hFoff r hr (x r))]
    exact Finset.prod_congr rfl (fun e he => hFrow e he (x (row e)))
  have hmean : (∏r,∑z,w r z*F r z)=∏e∈A,∑z,w (row e) z*f e z := by
    rw [hprod _ (by
      intro r hr
      simp only [hFoff r hr,mul_one,hw])]
    apply Finset.prod_congr rfl
    intro e he
    exact Finset.sum_congr rfl (fun z _ => by rw [hFrow e he z])
  have hh := ReadTwo.independentMean_product w F
  simpa only [ReadTwo.independentMean,ReadTwo.weightedMean,productChoiceWeight,hpoint,hmean] using hh

omit [Fintype Z] in
/-- Uniform independent binary categories factor over distinct physical rows. -/
theorem uniform_coordinate_product (row : E→R) (A : Finset E)
    (hinj : Set.InjOn row (↑A : Set E)) (f : E→Bool→ℝ) :
    (∑η : R→Bool,productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      ∏e∈A,f e (η (row e))) = ∏e∈A,∑a : Bool,(1/2 : ℝ)*f e a := by
  exact coordinate_product_average (fun _r : R => fun _a : Bool => (1/2 : ℝ)) row A hinj
    (fun _ => by norm_num) f

end PoissonReserve.R019
