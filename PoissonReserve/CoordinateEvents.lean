module

public import PoissonReserve.RedirectionLaw


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {I R S : Type*} [Fintype I] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq R]

def coordinateOutput (row : I → R) (accepts : I → S → Prop) (z : R → S) : Finset I := by
  classical
  exact Finset.univ.filter (fun e => accepts e (z (row e)))

/-- Distinct requested coordinates of a finite product law factor exactly. -/
theorem coordinate_inclusion (w : R → S → ℝ) (row : I → R)
    (accepts : I → S → Prop) [∀ e z, Decidable (accepts e z)] (A : Finset I)
    (hinj : Set.InjOn row (↑A : Set I)) (hw : ∀ r, ∑ z, w r z = 1) :
    inclusionMass (productChoiceWeight w) (coordinateOutput row accepts) A =
      ∏ e ∈ A, ∑ z, if accepts e z then w (row e) z else 0 := by
  classical
  let acc : R → S → Prop := fun r z => ∀ e ∈ A, row e = r → accepts e z
  have hevent : ∀ z : R → S,
      A ⊆ coordinateOutput row accepts z ↔ A.image row ⊆ selectedChoices acc z := by
    intro z
    constructor
    · intro h r hr
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
      have hg : acc (row e) (z (row e)) := by
        intro f hf hrow
        have hf' : accepts f (z (row f)) := by
          simpa only [coordinateOutput, Finset.mem_filter, Finset.mem_univ, true_and] using h hf
        simpa [hrow] using hf'
      simpa only [selectedChoices, Finset.mem_filter, Finset.mem_univ, true_and] using hg
    · intro h e he
      have hr := h (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      have hr' : acc (row e) (z (row e)) := by
        simpa only [selectedChoices, Finset.mem_filter, Finset.mem_univ, true_and] using hr
      simpa only [coordinateOutput, Finset.mem_filter, Finset.mem_univ, true_and] using hr' e he rfl
  have hmass : inclusionMass (productChoiceWeight w) (coordinateOutput row accepts) A =
      inclusionMass (productChoiceWeight w) (selectedChoices acc) (A.image row) := by
    unfold inclusionMass
    apply Finset.sum_congr rfl
    intro z _
    simp only [hevent z]
  rw [hmass, productChoice_inclusion_normalized _ _ _ hw, Finset.prod_image hinj]
  apply Finset.prod_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro z _
  have hac : acc (row e) z ↔ accepts e z := by
    constructor
    · intro h
      exact h e he rfl
    · intro h f hf hfrow
      have hfe : f = e := hinj hf he hfrow
      simpa [hfe] using h
  simp only [hac]

end PoissonReserve.R019
