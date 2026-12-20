module

public import PoissonReserve.ConcreteBank

/-! Exact finite-sum cancellation for equivariant completion likelihoods. -/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {Ω I : Type*} [Fintype Ω]

def finiteAverage (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f ω

theorem finiteAverage_congr {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) :
    finiteAverage f = finiteAverage g := by
  unfold finiteAverage
  congr 1
  exact Finset.sum_congr rfl (fun ω _ => h ω)

theorem finiteAverage_equiv (g : Ω ≃ Ω) (f : Ω → ℝ) :
    finiteAverage (fun ω => f (g ω)) = finiteAverage f := by
  unfold finiteAverage
  rw [g.sum_comp]

theorem finiteAverage_add (f g : Ω → ℝ) :
    finiteAverage (fun ω => f ω + g ω) = finiteAverage f + finiteAverage g := by
  simp only [finiteAverage, Finset.sum_add_distrib, mul_add]

theorem finiteAverage_const_mul (a : ℝ) (f : Ω → ℝ) :
    finiteAverage (fun ω => a * f ω) = a * finiteAverage f := by
  simp only [finiteAverage, ← Finset.mul_sum]
  ring

theorem finiteAverage_one [Nonempty Ω] : finiteAverage (fun _ : Ω => (1 : ℝ)) = 1 := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  simp [finiteAverage, h]

theorem finiteAverage_cancel_pair (g : Ω ≃ Ω) (w k : Ω → ℝ)
    (hw : ∀ ω, w (g ω) = w ω) (hk : ∀ ω, k ω + k (g ω) = 2) :
    finiteAverage (fun ω => w ω * k ω) = finiteAverage w := by
  have hinv : finiteAverage (fun ω => w ω * k (g ω)) =
      finiteAverage (fun ω => w ω * k ω) := by
    calc
      _ = finiteAverage (fun ω => w (g ω) * k (g ω)) :=
        finiteAverage_congr (fun ω => by rw [hw ω])
      _ = _ := finiteAverage_equiv g (fun ω => w ω * k ω)
  have hsum : finiteAverage (fun ω => w ω * k ω) +
      finiteAverage (fun ω => w ω * k (g ω)) = 2 * finiteAverage w := by
    rw [← finiteAverage_add]
    calc
      _ = finiteAverage (fun ω => 2 * w ω) :=
        finiteAverage_congr (fun ω => by rw [← mul_add, hk ω]; ring)
      _ = _ := finiteAverage_const_mul 2 w
  linarith

theorem finiteAverage_cancel_product [DecidableEq I]
    (g : I → Ω ≃ Ω) (k : I → Ω → ℝ) (S : Finset I) (w : Ω → ℝ)
    (hw : ∀ i ∈ S, ∀ ω, w (g i ω) = w ω)
    (hk : ∀ i ∈ S, ∀ ω, k i ω + k i (g i ω) = 2)
    (hother : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ ω, k j (g i ω) = k j ω) :
    finiteAverage (fun ω => w ω * ∏ i ∈ S, k i ω) = finiteAverage w := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      have hwi : ∀ ω, (w (g i ω) * ∏ j ∈ S, k j (g i ω)) =
          w ω * ∏ j ∈ S, k j ω := by
        intro ω
        rw [hw i (Finset.mem_insert_self i S) ω]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        exact hother i (Finset.mem_insert_self i S) j (Finset.mem_insert_of_mem hj)
          (fun he => hi (he ▸ hj)) ω
      have hc := finiteAverage_cancel_pair (g i) (fun ω => w ω * ∏ j ∈ S, k j ω)
        (k i) hwi (hk i (Finset.mem_insert_self i S))
      calc
        _ = finiteAverage (fun ω => (w ω * ∏ j ∈ S, k j ω) * k i ω) :=
          finiteAverage_congr (fun ω => by rw [Finset.prod_insert hi]; ring)
        _ = finiteAverage (fun ω => w ω * ∏ j ∈ S, k j ω) := hc
        _ = finiteAverage w := ih
          (fun j hj => hw j (Finset.mem_insert_of_mem hj))
          (fun j hj => hk j (Finset.mem_insert_of_mem hj))
          (fun j hj l hl => hother j (Finset.mem_insert_of_mem hj)
            l (Finset.mem_insert_of_mem hl))

end PoissonReserve.R019
