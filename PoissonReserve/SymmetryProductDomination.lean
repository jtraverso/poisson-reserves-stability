module

public import PoissonReserve.MarkedAvoidanceDomination

/-! Iterating local symmetry comparisons without assuming independence. -/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {Ω I : Type*} [Fintype Ω] [DecidableEq I]

theorem finiteAverage_product_domination (g : I → Ω ≃ Ω)
    (f h : I → Ω → ℝ) (S : Finset I)
    (hf : ∀ i ∈ S, ∀ ω, 0 ≤ f i ω) (hh : ∀ i ∈ S, ∀ ω, 0 ≤ h i ω)
    (hfcomm : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ ω, f j (g i ω) = f j ω)
    (hhcomm : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ ω, h j (g i ω) = h j ω)
    (hlocal : ∀ i ∈ S, ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) →
      (∀ ω, w (g i ω) = w ω) →
      finiteAverage (fun ω => w ω * f i ω) ≤ finiteAverage (fun ω => w ω * h i ω))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hwinv : ∀ i ∈ S, ∀ ω, w (g i ω) = w ω) :
    finiteAverage (fun ω => w ω * ∏ i ∈ S, f i ω) ≤
      finiteAverage (fun ω => w ω * ∏ i ∈ S, h i ω) := by
  induction S using Finset.induction_on generalizing w with
  | empty => exact le_rfl
  | @insert i S hi ih =>
      have hnot : ∀ j ∈ S, i ≠ j := by
        intro j hj he
        exact hi (he ▸ hj)
      have hwrest : ∀ ω, 0 ≤ w ω * ∏ j ∈ S, f j ω := by
        intro ω
        exact mul_nonneg (hw ω) (Finset.prod_nonneg
          (fun j hj => hf j (Finset.mem_insert_of_mem hj) ω))
      have hinv : ∀ ω, (w (g i ω) * ∏ j ∈ S, f j (g i ω)) =
          w ω * ∏ j ∈ S, f j ω := by
        intro ω
        rw [hwinv i (Finset.mem_insert_self i S) ω]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        exact hfcomm i (Finset.mem_insert_self i S) j (Finset.mem_insert_of_mem hj) (hnot j hj) ω
      have hstep := hlocal i (Finset.mem_insert_self i S)
        (fun ω => w ω * ∏ j ∈ S, f j ω) hwrest hinv
      have hwi : ∀ ω, 0 ≤ w ω * h i ω := fun ω =>
        mul_nonneg (hw ω) (hh i (Finset.mem_insert_self i S) ω)
      have hiinv : ∀ j ∈ S, ∀ ω, w (g j ω) * h i (g j ω) = w ω * h i ω := by
        intro j hj ω
        rw [hwinv j (Finset.mem_insert_of_mem hj) ω,
          hhcomm j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i S) (Ne.symm (hnot j hj)) ω]
      have hind := ih
        (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hh j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk => hfcomm j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
        (fun j hj k hk => hhcomm j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
        (fun j hj => hlocal j (Finset.mem_insert_of_mem hj))
        (fun ω => w ω * h i ω) hwi hiinv
      calc
        _ = finiteAverage (fun ω => (w ω * ∏ j ∈ S, f j ω) * f i ω) :=
          finiteAverage_congr (fun ω => by rw [Finset.prod_insert hi]; ring)
        _ ≤ finiteAverage (fun ω => (w ω * ∏ j ∈ S, f j ω) * h i ω) := hstep
        _ = finiteAverage (fun ω => (w ω * h i ω) * ∏ j ∈ S, f j ω) :=
          finiteAverage_congr (fun _ => by ring)
        _ ≤ finiteAverage (fun ω => (w ω * h i ω) * ∏ j ∈ S, h j ω) := hind
        _ = _ := finiteAverage_congr (fun ω => by rw [Finset.prod_insert hi]; ring)

end PoissonReserve.R019
