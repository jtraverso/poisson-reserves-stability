module

public import PoissonReserve.FinitePosterior

/-! A normalized observed-state restart kernel, including unreachable inputs. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

def observedRestartKernel (μ : Ω → ℝ) (before after : Ω → X) (x y : X) : ℝ := by
  classical
  exact if observationMass μ before x = 0 then (if x = y then 1 else 0)
  else ∑ ω, if after ω = y then finitePosteriorWeight μ before x ω else 0

omit [Fintype X] in
theorem observedRestartKernel_nonneg (μ : Ω → ℝ) (before after : Ω → X)
    (hμ : ∀ ω, 0 ≤ μ ω) (x y : X) : 0 ≤ observedRestartKernel μ before after x y := by
  classical
  unfold observedRestartKernel
  split_ifs
  · norm_num
  · norm_num
  · apply Finset.sum_nonneg
    intro ω _
    split_ifs
    · exact finitePosteriorWeight_nonneg μ before hμ x ω
    · exact le_rfl

theorem observedRestartKernel_row (μ : Ω → ℝ) (before after : Ω → X) (x : X) :
    ∑ y, observedRestartKernel μ before after x y = 1 := by
  classical
  by_cases hx : observationMass μ before x = 0
  · simp [observedRestartKernel, hx]
  · simp only [observedRestartKernel, ite_eq_right hx]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact finitePosteriorWeight_sum μ before x hx

omit [Fintype X] in
theorem observedRestartKernel_balance (μ : Ω → ℝ) (before after : Ω → X)
    (hμ : ∀ ω, 0 ≤ μ ω) (x y : X) :
    observationMass μ before x * observedRestartKernel μ before after x y =
      ∑ ω, if before ω = x ∧ after ω = y then μ ω else 0 := by
  classical
  by_cases hx : observationMass μ before x = 0
  · rw [hx, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hp : before ω = x ∧ after ω = y
    · rw [ite_eq_left hp]
      apply weight_zero_of_observationMass_zero μ before hμ ω
      rw [hp.1, hx]
    · simp [hp]
  · rw [observedRestartKernel, ite_eq_right hx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases ha : after ω = y
    · simp only [ha, and_true, ite_true]
      exact observationMass_mul_posterior μ before hμ x ω
    · simp [ha]

theorem observedRestartKernel_transport (μ : Ω → ℝ) (before after : Ω → X)
    (hμ : ∀ ω, 0 ≤ μ ω) (y : X) :
    (∑ x, observationMass μ before x * observedRestartKernel μ before after x y) =
      observationMass μ after y := by
  classical
  simp_rw [observedRestartKernel_balance μ before after hμ]
  rw [Finset.sum_comm]
  unfold observationMass
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ha : after ω = y <;> simp [ha]

omit [Fintype X] in
theorem observedRestartKernel_support (μ : Ω → ℝ) (before after : Ω → X)
    (R : X → X → Prop) (hrefl : ∀ x, R x x)
    (hpath : ∀ ω, μ ω ≠ 0 → R (before ω) (after ω)) (x y : X)
    (hK : observedRestartKernel μ before after x y ≠ 0) : R x y := by
  classical
  by_contra hn
  apply hK
  unfold observedRestartKernel
  by_cases hx : observationMass μ before x = 0
  · rw [ite_eq_left hx]
    have hxy : x ≠ y := by intro h; subst y; exact hn (hrefl x)
    simp [hxy]
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro ω _
    by_cases ha : after ω = y
    · rw [ite_eq_left ha]
      unfold finitePosteriorWeight
      by_cases hb : before ω = x
      · have hz : μ ω = 0 := by
          by_contra hne
          have h := hpath ω hne
          rw [hb, ha] at h
          exact hn h
        simp [hz]
      · simp [hb]
    · simp [ha]

end PoissonReserve.R019
