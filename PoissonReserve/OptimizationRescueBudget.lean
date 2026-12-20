module

public import PoissonReserve.OptimizationRescueDefinitions


@[expose] public section

noncomputable section
namespace PoissonReserve.R020
open R019

/-- A polynomial positivity certificate covers every sufficiently large block count. -/
theorem rescue_optimized_budget_general (s d : ℝ) (hs : 27 ≤ s)
    (hd : (7*s-2)/2 ≤ d) : rescueCoarseBudget d ≤ 43/(8736*s) := by
  have hs0 : 0<s := by linarith
  have hd0 : 0<d := by linarith
  have hx : 0≤s-27 := by linarith
  have hy : 0≤d-(7*s-2)/2 := by linarith
  have hp : 0≤58996*(s-27)^3 + 50568*(s-27)^2*(d-(7*s-2)/2) +
      3260460*(s-27)^2 + 14448*(s-27)*(d-(7*s-2)/2)^2 +
      2282448*(s-27)*(d-(7*s-2)/2) + 46539612*(s-27) +
      1376*(d-(7*s-2)/2)^3 + 385968*(d-(7*s-2)/2)^2 +
      24766152*(d-(7*s-2)/2) + 40911076 := by positivity
  have heq : 1376*d^3-8736*s*(48*d+107)=
      58996*(s-27)^3 + 50568*(s-27)^2*(d-(7*s-2)/2) +
      3260460*(s-27)^2 + 14448*(s-27)*(d-(7*s-2)/2)^2 +
      2282448*(s-27)*(d-(7*s-2)/2) + 46539612*(s-27) +
      1376*(d-(7*s-2)/2)^3 + 385968*(d-(7*s-2)/2)^2 +
      24766152*(d-(7*s-2)/2) + 40911076 := by ring
  unfold rescueCoarseBudget
  apply (div_le_div_iff₀ (by positivity : 0<32*d^3) (by positivity : 0<8736*s)).mpr
  nlinarith [heq]

theorem rescue_optimized_budget_cutoff (s : ℕ) (hs : 1≤s) (hs26 : s≤26) :
    0<rescueOptimizedCutoff s ∧
    rescueCoarseBudget (rescueOptimizedCutoff s)≤43/(8736*(s : ℝ)) := by
  interval_cases s <;> norm_num [rescueOptimizedCutoff,rescueCoarseBudget]

theorem rescue_optimized_budget_above_cutoff (s d : ℕ) (hs : 1≤s) (hs26 : s≤26)
    (hd : rescueOptimizedCutoff s≤d) : rescueCoarseBudget d≤43/(8736*(s : ℝ)) := by
  have hc:=rescue_optimized_budget_cutoff s hs hs26
  have hc0 : (0:ℝ)<rescueOptimizedCutoff s := by exact_mod_cast hc.1
  have hcd : (rescueOptimizedCutoff s : ℝ)≤d := by exact_mod_cast hd
  exact (rescueCoarseBudget_antitone _ _ hc0 hcd).trans hc.2

/-- The reserve expenditure corresponding exactly to the denominator 91. -/
theorem rescue_optimized_threshold (s : ℝ) (hs : s≠0) :
    2*(43/(8736*s))=1/(48*s)-1/(91*s) := by
  field_simp
  ring

end PoissonReserve.R020
