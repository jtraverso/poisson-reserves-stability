module

public import PoissonReserve.ArrayCurvatureAdapter


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A single unpinned row budget gives the exact degree-two reserve. -/
theorem array_degree_two_of_budget (q : Finset E → ℝ) (b : E → ℝ)
    (r θ : ℝ) (w : Unpinned (∅ : Finset E) → ℝ)
    (hq : q ∅ = 1) (hp : ∀ e : Unpinned (∅ : Finset E), 0 < q (insert e.val ∅))
    (hr : 2 ≤ r) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hcard : (Fintype.card (Unpinned (∅ : Finset E)) : ℝ) ≤ r)
    (hw : ∀ e, 0 < w e)
    (hrow : ∀ e, (∑ f ∈ Finset.univ.erase e,
      |arrayConditionalRatio q ∅ e f - 1| * (w f / w e)) ≤ θ) :
    2 * arrayCoefficient q b 2 ≤
      (1 - (1 - θ) / r) * arrayCoefficient q b 1 ^ 2 := by
  have hgap : 0 < 1 - θ := by linarith
  have hr0 : 0 < r := by linarith
  have hD : 1 < r / (1 - θ) := (lt_div_iff₀ hgap).mpr (by linarith)
  have hDcard : (Fintype.card (Unpinned (∅ : Finset E)) : ℝ) ≤
      (r / (1 - θ) - (∅ : Finset E).card) * (1 - θ) := by
    simpa [ne_of_gt hgap] using hcard
  have hplane := rawConditionalHessian_of_budget q (r / (1 - θ)) θ ∅ w
    (by rw [hq]; norm_num) hp hw hrow (by simp; positivity) hDcard
  have hrec := rawConditionalHessian_coefficient_recurrence b q (r / (1 - θ)) hD
    (by rw [hq]; norm_num) hplane
  have h1 := arrayIterate_empty_factorial b q 1
  have h2 := arrayIterate_empty_factorial b q 2
  change arrayContraction b q ∅ = _ at h1
  change arrayContraction b (arrayContraction b q) ∅ = _ at h2
  rw [hq, one_mul, h1, h2] at hrec
  norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat, mul_one, one_mul] at hrec
  have heq : (r / (1 - θ) - 1) / (r / (1 - θ)) = 1 - (1 - θ) / r := by
    field_simp
  simpa [heq] using hrec

end PoissonReserve.R019
