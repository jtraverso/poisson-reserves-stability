module

public import PoissonReserve.Paper1.Examples
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# P10–P12: generic complements and the exact rational checks of the examples

Generic part (any law with a factorial reserve):

* `generatingPolynomial_coeff_support`: activities supported on `F` give zero coefficients
  above `|F|` (support ranks);
* `FactorialReserve.weighted_load_support`: P12 with the sum cut at a certified support rank;
* `profile_sum_le_binomial`, `FactorialReserve.weighted_load_binomial`: P12 with the majorant
  `e^{-tb} (1 + Λ(t)/N)^N` when `1/N ≤ γ`;
* `div_factorial_div_choose`, `choose_mul_pow_div_choose`: conversions of the Markov divisors.

Rational part: every inequality of the two examples of `SOBRECARGA-091755.md` and
`COMPOSICION-Y-CARGAS-PONDERADAS.md`, including the comparisons with R020 and with
Poisson in all admissible degrees, and the lower bound for the best Poisson exponential
bound (`poisson_exponential_lower`, for every tilt `u > 0`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1

section Generic
variable {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω]

omit [Fintype ι] in
/-- Coefficients of the generating polynomial vanish above the size of the support. -/
theorem generatingPolynomial_coeff_support (μ : Ω → ℝ) (M : Ω → Finset ι) (w : ι → ℝ)
    (F : Finset ι) (hw : ∀ e ∉ F, w e = 0) (j : ℕ) (hj : F.card < j) :
    (generatingPolynomial μ M w).coeff j = 0 := by
  rw [generatingPolynomial_coeff, homogeneousMoment]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [Finset.sum_eq_zero fun t ht => ?_, mul_zero]
  obtain ⟨_, htj⟩ := Finset.mem_powersetCard.mp ht
  have hnot : ¬ t ⊆ F := fun hsub => by have := Finset.card_le_card hsub; omega
  obtain ⟨e, he, heF⟩ := Finset.not_subset.mp hnot
  exact Finset.prod_eq_zero he (hw e heF)

omit [DecidableEq ι] [Fintype ι] in
/-- Exponential Markov step shared by the P12 bounds. -/
theorem eventMass_le_exp_eval {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (M : Ω → Finset ι)
    (c : ι → ℝ) (t : ℝ) (ht : 0 ≤ t) (b : ℝ)
    [DecidablePred fun ω => b ≤ ∑ e ∈ M ω, c e] :
    eventMass μ (fun ω => b ≤ ∑ e ∈ M ω, c e) ≤
      Real.exp (-(t * b)) * (generatingPolynomial μ M (expActivity c t)).eval 1 := by
  have heval : (generatingPolynomial μ M (expActivity c t)).eval 1 =
      ∑ ω, μ ω * Real.exp (t * ∑ e ∈ M ω, c e) := by
    simp [generatingPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_prod, expActivity,
      Finset.mul_sum, Real.exp_sum]
  rw [heval, eventMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with hω
  · have hone : 1 ≤ Real.exp (-(t * b)) * Real.exp (t * ∑ e ∈ M ω, c e) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hω ht])
    nlinarith [mul_le_mul_of_nonneg_left hone (hμ ω)]
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hμ ω) (Real.exp_pos _).le)

/-- P12 with the sum cut at a support rank `n`: costs vanishing off `F` with `|F| ≤ n ≤ r`. -/
theorem FactorialReserve.weighted_load_support {μ : Ω → ℝ} {M : Ω → Finset ι} {γ : ℝ} {r : ℕ}
    (h : FactorialReserve μ M γ r) (c : ι → ℝ) (hc : ∀ e, 0 ≤ c e) (F : Finset ι)
    (hcF : ∀ e ∉ F, c e = 0) (n : ℕ) (hFn : F.card ≤ n) (hnr : n ≤ r) (t : ℝ) (ht : 0 ≤ t)
    (b : ℝ) [DecidablePred fun ω => b ≤ ∑ e ∈ M ω, c e] :
    eventMass μ (fun ω => b ≤ ∑ e ∈ M ω, c e) ≤
      Real.exp (-(t * b)) * ∑ j ∈ Finset.range (n + 1),
        lawIntensity μ M (expActivity c t) ^ j / (j.factorial : ℝ) * degreeProfile γ j := by
  have hw : ∀ e, 0 ≤ expActivity c t e := fun e =>
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hc e)))
  have hwF : ∀ e ∉ F, expActivity c t e = 0 := fun e he => by
    simp [expActivity, hcF e he]
  have hdeg : (generatingPolynomial μ M (expActivity c t)).natDegree < n + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
      ((Polynomial.degree_le_iff_coeff_zero _ _).mpr fun N hN =>
        generatingPolynomial_coeff_support μ M _ F hwF N (by
          have : (n : WithBot ℕ) < N := hN
          have : n < N := by exact_mod_cast this
          omega)))
  refine (eventMass_le_exp_eval h.prob.1 M c t ht b).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simpa using h.profile _ hw j (hjn.trans hnr)

/-- For natural `N ≥ j`, `∏_{a<j} (N - a) = j! · binom(N, j)` in `ℝ`. -/
theorem prod_range_natCast_sub (N j : ℕ) (hjN : j ≤ N) :
    ∏ a ∈ Finset.range j, ((N : ℝ) - a) = (j.factorial : ℝ) * N.choose j := by
  have hd := Nat.descFactorial_eq_prod_range N j
  have : (N.descFactorial j : ℝ) = ∏ a ∈ Finset.range j, ((N : ℝ) - a) := by
    rw [hd, Nat.cast_prod]
    exact Finset.prod_congr rfl fun a ha => by
      rw [Nat.cast_sub ((Finset.mem_range.mp ha).le.trans hjN)]
  rw [← this]
  exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N j

/-- The truncated reserve sum is at most the binomial majorant `(1 + Λ/N)^N`
whenever `1/N ≤ γ` and `r γ ≤ 1`. -/
theorem profile_sum_le_binomial (Λ γ : ℝ) (hΛ : 0 ≤ Λ) (r N : ℕ) (hN : 0 < N)
    (hγN : 1 / (N : ℝ) ≤ γ) (hrγ : (r : ℝ) * γ ≤ 1) :
    ∑ j ∈ Finset.range (r + 1), Λ ^ j / (j.factorial : ℝ) * degreeProfile γ j ≤
      (1 + Λ / N) ^ N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hγ : 0 ≤ γ := (one_div_pos.mpr hNpos).le.trans hγN
  have hrN : r ≤ N := by
    have h1 : (r : ℝ) * (1 / N) ≤ 1 := (mul_le_mul_of_nonneg_left hγN (Nat.cast_nonneg r)).trans hrγ
    rw [mul_one_div, div_le_one hNpos] at h1
    exact_mod_cast h1
  have hterm : ∀ j ≤ r, Λ ^ j / (j.factorial : ℝ) * degreeProfile γ j ≤
      (N.choose j : ℝ) * (Λ / N) ^ j := by
    intro j hjr
    have hjγ : (j : ℝ) * γ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjr) hγ).trans hrγ
    have hmono := degreeProfile_antitone_parameter γ (1 / N) j hγ hγN hjγ
    refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans (le_of_eq ?_)
    rw [← capacityCoeff_eq_profile Λ N hNpos, capacityCoeff,
      prod_range_natCast_sub N j (hjr.trans hrN)]
    have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    field_simp
  calc _ ≤ ∑ j ∈ Finset.range (r + 1), (N.choose j : ℝ) * (Λ / N) ^ j :=
        Finset.sum_le_sum fun j hj => hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (Λ / N) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
          fun j _ _ => by positivity
    _ = (1 + Λ / N) ^ N := by
        rw [add_comm (1 : ℝ), add_pow]
        exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]

/-- P12 with the majorant `e^{-tb} (1 + Λ(t)/N)^N`, for any integer `N` with `1/N ≤ γ`. -/
theorem FactorialReserve.weighted_load_binomial {μ : Ω → ℝ} {M : Ω → Finset ι} {γ : ℝ} {r : ℕ}
    (h : FactorialReserve μ M γ r) (c : ι → ℝ) (hc : ∀ e, 0 ≤ c e) (t : ℝ) (ht : 0 ≤ t)
    (b : ℝ) [DecidablePred fun ω => b ≤ ∑ e ∈ M ω, c e] (N : ℕ) (hN : 0 < N)
    (hγN : 1 / (N : ℝ) ≤ γ) (hrγ : (r : ℝ) * γ ≤ 1) :
    eventMass μ (fun ω => b ≤ ∑ e ∈ M ω, c e) ≤
      Real.exp (-(t * b)) * (1 + lawIntensity μ M (expActivity c t) / N) ^ N := by
  have hw : ∀ e, 0 ≤ expActivity c t e := fun e =>
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hc e)))
  exact (h.weighted_load c hc t ht b).trans (mul_le_mul_of_nonneg_left
    (profile_sum_le_binomial _ γ (lawIntensity_nonneg μ M h.prob.1 _ hw) r N hN hγN hrγ)
    (Real.exp_pos _).le)

end Generic

/-- Markov divisor in falling-factorial form. -/
theorem div_factorial_div_choose (a p : ℝ) (k j : ℕ) (hjk : j ≤ k) :
    a / (j.factorial : ℝ) * p / (k.choose j : ℝ) = a * p / (k.descFactorial j : ℝ) := by
  have hc : (k.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjk).ne'
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

/-- Integer-capacity bound in falling-factorial form. -/
theorem choose_mul_pow_div_choose (ρ : ℝ) (N k j : ℕ) (hjk : j ≤ k) :
    (N.choose j : ℝ) * ρ ^ j / (k.choose j : ℝ) =
      ρ ^ j * (N.descFactorial j : ℝ) / (k.descFactorial j : ℝ) := by
  have hc : (k.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjk).ne'
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

/-- Factorial-moment overload bound `Λ^j C_j(γ) / (k)_j`. -/
def overloadBound (Λ γ : ℝ) (k j : ℕ) : ℝ :=
  Λ ^ j * degreeProfile γ j / (k.descFactorial j : ℝ)

/-! ## P10: overload of a fixed resource in the 48-block cycle (`Λ_F = 384425/36099`) -/

/-- Atlas reserve at `j = 16`: the bound rounded up to twelve decimals (receipt). -/
theorem overload_atlas_value_sharp :
    overloadBound (384425 / 36099) (18351 / 200000 / 48) 26 16 < 195248083 / 10 ^ 12 := by
  norm_num [overloadBound, degreeProfile, Finset.prod_range_succ, Nat.descFactorial]

set_option maxHeartbeats 0 in
/-- With R020 (`γ = 1/(91·48)`) no admissible degree certifies the budget `2·10⁻⁴`. -/
theorem overload_r020_all_degrees :
    ∀ j ≤ 26, 1 / 5000 < overloadBound (384425 / 36099) (1 / 91 / 48) 26 j := by
  intro j hj
  interval_cases j <;>
    norm_num [overloadBound, degreeProfile, Finset.prod_range_succ, Nat.descFactorial]

set_option maxHeartbeats 0 in
/-- Without reserve (`γ = 0`, Poisson comparison) no admissible degree certifies it either. -/
theorem overload_poisson_all_degrees :
    ∀ j ≤ 26, 1 / 5000 < overloadBound (384425 / 36099) 0 26 j := by
  intro j hj
  interval_cases j <;>
    norm_num [overloadBound, degreeProfile, Finset.prod_range_succ, Nat.descFactorial]

/-! ## P11: two independent rescues, total load `≥ 52` -/

/-- Common rate, real capacities `48/g`, degree 32. -/
theorem composition_common_rate_value :
    overloadBound (2 * (384425 / 36099)) (18351 / 200000 / 96) 52 32 < 6005924 / 10 ^ 14 := by
  norm_num [overloadBound, degreeProfile, Finset.prod_range_succ, Nat.descFactorial]

/-- `⌈48/g⌉ = 524`. -/
theorem ceil_capacity_48 : ⌈(48 : ℝ) / (18351 / 200000)⌉₊ = 524 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- Integer capacities `N₁ = N₂ = 524`, degree 32. -/
theorem composition_integer_value :
    (2 * (384425 / 36099) / 1048 : ℝ) ^ 32 * (Nat.descFactorial 1048 32 : ℝ) /
      (Nat.descFactorial 52 32 : ℝ) < 6010737 / 10 ^ 14 := by
  norm_num [Nat.descFactorial]

set_option maxHeartbeats 0 in
/-- With R020 (`γ = 1/(91·96)`) every admissible degree exceeds `9.063413·10⁻⁸ > 7·10⁻⁸`. -/
theorem composition_r020_all_degrees :
    ∀ j ≤ 52, 9063413 / 10 ^ 14 < overloadBound (2 * (384425 / 36099)) (1 / 91 / 96) 52 j := by
  intro j hj
  interval_cases j <;>
    norm_num [overloadBound, degreeProfile, Finset.prod_range_succ, Nat.descFactorial]

/-! ## P12: weighted load `W ≥ 42` with costs 1 and 2 on 24 + 24 edges, `u = e^t = 7/4` -/

set_option maxHeartbeats 0 in
/-- Reserve sum cut at the support rank 48. -/
theorem weighted_atlas_value :
    (4 / 7 : ℝ) ^ 42 * ∑ j ∈ Finset.range 49,
      (45 / 32 * (384425 / 36099)) ^ j / (j.factorial : ℝ) * degreeProfile (18351 / 200000 / 48) j
      < 160249 / 10 ^ 9 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, degreeProfile, Finset.prod_range_succ,
    Finset.prod_range_zero, Nat.factorial]
  norm_num

set_option maxHeartbeats 0 in
/-- Same sum up to the physical rank 96 (no support truncation). -/
theorem weighted_atlas_value_rank :
    (4 / 7 : ℝ) ^ 42 * ∑ j ∈ Finset.range 97,
      (45 / 32 * (384425 / 36099)) ^ j / (j.factorial : ℝ) * degreeProfile (18351 / 200000 / 48) j
      < 160249 / 10 ^ 9 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, degreeProfile, Finset.prod_range_succ,
    Finset.prod_range_zero, Nat.factorial]
  norm_num

/-- Binomial majorant with `N = ⌈48/g⌉ = 524`. -/
theorem weighted_binomial_value :
    (4 / 7 : ℝ) ^ 42 * (1 + 45 / 32 * (384425 / 36099) / 524) ^ 524 < 9 / 50000 := by
  rw [show (524 : ℕ) = 4 * 131 from rfl, pow_mul]
  norm_num

set_option maxHeartbeats 0 in
theorem poisson_lower_sum :
    188499 / 10 ^ 9 < (∑ i ∈ Finset.range 40, (2995 / 200 : ℝ) ^ i / (i.factorial : ℝ)) /
      (7 / 4) ^ 42 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- The best Poisson exponential bound for the same costs stays above `1.88499·10⁻⁴`
(hence above the budget `9/50000`) for every tilt `u > 0`:
`B(u) = u^{-42} exp(μ (u + u² - 2)/2)`, `μ = 384425/36099`. -/
theorem poisson_exponential_lower (u : ℝ) (hu : 0 < u) :
    188499 / 10 ^ 9 < Real.exp (384425 / 36099 * (u + u ^ 2 - 2) / 2) / u ^ 42 := by
  set v : ℝ := 7 / 4 with hv
  have hv0 : 0 < v := by norm_num [hv]
  have hlog : Real.log u ≤ Real.log v + (u / v - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hu hv0)
    rw [Real.log_div hu.ne' hv0.ne'] at this
    linarith
  have hpow : u ^ 42 ≤ v ^ 42 * Real.exp (42 * (u / v - 1)) := by
    have h1 : u ^ 42 = Real.exp (42 * Real.log u) := by
      rw [show (42 : ℝ) = ((42 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hu]
    have h2 : v ^ 42 = Real.exp (42 * Real.log v) := by
      rw [show (42 : ℝ) = ((42 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hv0]
    rw [h1, h2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hquad : 2995 / 200 ≤
      384425 / 36099 * (u + u ^ 2 - 2) / 2 - 42 * (u / v - 1) := by
    rw [hv]
    nlinarith [sq_nonneg (u - 1348327 / 768850)]
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2995 / 200 by norm_num) 40
  have hupos : 0 < u ^ 42 := by positivity
  have hE : Real.exp (2995 / 200) * Real.exp (42 * (u / v - 1)) ≤
      Real.exp (384425 / 36099 * (u + u ^ 2 - 2) / 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  refine poisson_lower_sum.trans_le ?_
  rw [div_le_div_iff₀ (by positivity) hupos]
  calc (∑ i ∈ Finset.range 40, (2995 / 200 : ℝ) ^ i / (i.factorial : ℝ)) * u ^ 42
      ≤ Real.exp (2995 / 200) * (v ^ 42 * Real.exp (42 * (u / v - 1))) :=
        mul_le_mul hsum hpow hupos.le (Real.exp_pos _).le
    _ = Real.exp (2995 / 200) * Real.exp (42 * (u / v - 1)) * v ^ 42 := by ring
    _ ≤ Real.exp (384425 / 36099 * (u + u ^ 2 - 2) / 2) * (7 / 4) ^ 42 := by
        rw [hv]; exact mul_le_mul_of_nonneg_right hE (by positivity)

end PoissonReserve.Paper1
