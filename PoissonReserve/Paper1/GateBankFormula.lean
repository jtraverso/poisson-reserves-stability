module

public import PoissonReserve.Paper1.BankCharge
public import Mathlib.Tactic.NormNum

/-!
# The factor `K_j^*` is the one written in R025

`W_j(t) = [1-α+α(1-θ+θt)²]^n [1-αθ+αθt]^ε` with `j = 2n+ε`, and `K_j^* = Σ_r [t^r] W_j ρ_r`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1
open R019

/-- `W_j` exactly as in R025, in the variable `t = X`. -/
def noteW (α θ : ℝ) (j : ℕ) : ℝ[X] :=
  (C (1 - α) + C α * (C (1 - θ) + C θ * X) ^ 2) ^ (j / 2) *
    (C (1 - α * θ) + C (α * θ) * X) ^ (j % 2)

theorem noteW_comp (α θ : ℝ) (j : ℕ) : (noteW α θ j).comp (X + 1) = gatePoly α θ j := by
  have two : (C (2 : ℝ) : ℝ[X]) = 2 := rfl
  have e1 : (C (1 - α) + C α * (C (1 - θ) + C θ * X) ^ 2 : ℝ[X]).comp (X + 1) =
      1 + C (2 * α * θ) * X + C (α * θ ^ 2) * X ^ 2 := by
    rw [add_comp, mul_comp, pow_comp, add_comp, mul_comp, C_comp, C_comp, C_comp, C_comp, X_comp]
    rw [C_sub, C_sub, C_mul, C_mul, C_mul, C_pow, C_1, two]
    ring
  have e2 : (C (1 - α * θ) + C (α * θ) * X : ℝ[X]).comp (X + 1) = 1 + C (α * θ) * X := by
    rw [add_comp, mul_comp, C_comp, C_comp, X_comp, C_sub, C_1]
    ring
  unfold noteW gatePoly
  rw [mul_comp, pow_comp, pow_comp, e1, e2]

theorem diffEval_shift (c : ℕ → ℝ) (n : ℕ) : ∀ r, diffEval c r ((X + 1) ^ n) = c (r + n) := by
  induction n with
  | zero => intro r; rw [pow_zero, diffEval_one, add_zero]
  | succ n ih =>
    intro r
    rw [pow_succ', add_mul, one_mul, diffEval_add, diffEval_X_mul, ih, ih,
      show r + (n + 1) = r + 1 + n by omega]
    ring

theorem diffEval_comp (c : ℕ → ℝ) (p : ℝ[X]) :
    diffEval c 0 (p.comp (X + 1)) = p.sum fun r a => a * c r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, diffEval_add, hp, hq, sum_add_index p q _ (by simp) (by intros; ring)]
  | monomial n a =>
    rw [monomial_comp, diffEval_C_mul, diffEval_shift, sum_monomial_index a _ (by simp), zero_add]

theorem gatePoly_natDegree_le (α θ : ℝ) (j : ℕ) : (gatePoly α θ j).natDegree ≤ j := by
  unfold gatePoly
  have h1 : (1 + C (2 * α * θ) * X + C (α * θ ^ 2) * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
    compute_degree
  have h2 : (1 + C (α * θ) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  have h3 := natDegree_pow_le_of_le (j / 2) h1
  have h4 := natDegree_pow_le_of_le (j % 2) h2
  refine natDegree_mul_le.trans ?_
  omega

/-- The defining formula of `K_j^*` in R025. -/
theorem gateBankFactor_formula (d q c : ℝ) (j : ℕ) :
    gateBankFactor d q c j =
      (noteW (gateAlpha (gateTheta q c)) (gateTheta q c) j).sum fun r a => a * rescueBankRho d r := by
  unfold gateBankFactor
  rw [diffEvalTrunc_eq _ _ _ (gatePoly_natDegree_le _ _ _), ← noteW_comp, diffEval_comp]

/-- `θ = λ / (d q + λ)`, as in R025. -/
theorem gateTheta_note (d q t : ℝ) (hd : 0 < d) (hq : 0 < q) (ht : 0 ≤ t) :
    gateTheta q (t / d) = t / (d * q + t) := by
  have h1 : d * q + t ≠ 0 := by positivity
  have h2 : q + t / d ≠ 0 := by positivity
  unfold gateTheta
  field_simp

/-- The numerical value recorded in R025 at `d = 7`, `j = 2`, `λ = 1`, `q = 13/15`. -/
theorem gateBankFactor_example : gateBankFactor 7 (13 / 15) (1 / 7) 2 = 36169 / 36079 := by
  have hθ : gateTheta (13 / 15) (1 / 7) = 15 / 106 := by norm_num [gateTheta]
  have hα : gateAlpha (15 / 106) = 11236 / 36079 := by norm_num [gateAlpha]
  unfold gateBankFactor gatePoly diffEvalTrunc
  rw [hθ, hα]
  norm_num [Finset.sum_range_succ, diffs, rescueBankRho, bankDenominator, Finset.prod_range_succ,
    coeff_one, coeff_X, coeff_X_pow, coeff_C_mul]

end PoissonReserve.Paper1
