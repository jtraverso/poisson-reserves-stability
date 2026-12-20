module

public import PoissonReserve.Paper1.Composition

/-!
# Reserves of concrete stages and tails of the composed load (P11)
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1

variable {Ω S : Type*} [Fintype Ω]

section Trajectories
variable (κ : ℕ → S → Ω → ℝ) (next : ℕ → S → Ω → S) (L : ℕ → S → Ω → ℕ)

/-- Joint weight of a trajectory of `m` stages started at stage `i` in state `s`. -/
def pathWeight : (m : ℕ) → ℕ → S → (Fin m → Ω) → ℝ
  | 0, _, _, _ => 1
  | m + 1, i, s, ω => κ i s (ω 0) * pathWeight m (i + 1) (next i s (ω 0)) (Fin.tail ω)

/-- Total load along a trajectory, counting every occurrence. -/
def pathLoad : (m : ℕ) → ℕ → S → (Fin m → Ω) → ℕ
  | 0, _, _, _ => 0
  | m + 1, i, s, ω => L i s (ω 0) + pathLoad m (i + 1) (next i s (ω 0)) (Fin.tail ω)

/-- `futureLoad` is the binomial-moment polynomial of the actual joint law. -/
theorem futureLoad_eq_loadPolynomial (m : ℕ) : ∀ i s,
    futureLoad κ next L m i s = loadPolynomial (pathWeight κ next m i s) (pathLoad next L m i s) := by
  induction m with
  | zero => intro i s; simp [futureLoad, loadPolynomial, pathWeight, pathLoad]
  | succ m ih =>
    intro i s
    rw [futureLoad, loadPolynomial, ← (Fin.consEquiv fun _ : Fin (m + 1) => Ω).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih, loadPolynomial, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, pathWeight, pathLoad, Fin.cons_zero, Fin.tail_cons,
      C_mul, pow_add]
    ring

omit [Fintype Ω] in
theorem pathWeight_nonneg (hκ : ∀ i s ω, 0 ≤ κ i s ω) (m : ℕ) :
    ∀ i s ω, 0 ≤ pathWeight κ next m i s ω := by
  induction m with
  | zero => intro _ _ _; exact zero_le_one
  | succ m ih => intro i s ω; exact mul_nonneg (hκ _ _ _) (ih _ _ _)

end Trajectories

/-- Factorial Markov inequality for a load of a finite law. -/
theorem load_tail (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → ℕ) (k j : ℕ) (hjk : j ≤ k) :
    eventMass μ (fun ω => k ≤ X ω) ≤ (loadPolynomial μ X).coeff j / (k.choose j : ℝ) := by
  have hc : (0 : ℝ) < k.choose j := by exact_mod_cast Nat.choose_pos hjk
  rw [le_div_iff₀ hc, loadPolynomial_coeff, eventMass, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with hω
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose j hω) (hμ ω)
  · rw [zero_mul]
    exact mul_nonneg (hμ ω) (Nat.cast_nonneg _)

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
/-- The load polynomial of a fixed resource is the generating polynomial at its indicator. -/
theorem loadPolynomial_resource_coeff (μ : Ω → ℝ) (M : Ω → Finset ι) (F : Finset ι) (j : ℕ) :
    (loadPolynomial μ fun ω => (M ω ∩ F).card).coeff j =
      (generatingPolynomial μ M (indicator F)).coeff j := by
  rw [loadPolynomial_coeff, coeff_indicator]

/-- A reserve `g/s` gives the real-capacity stage majorant with capacity `q = s/g`,
also above the rank, as long as the capacity coefficients are nonnegative. -/
theorem FactorialReserve.stage_capacity {μ : Ω → ℝ} {M : Ω → Finset ι} {q : ℝ} {r : ℕ}
    (h : FactorialReserve μ M (1 / q) r) (hq : 0 < q) (F : Finset ι) (n : ℕ) (hn : (n : ℝ) ≤ q)
    (j : ℕ) (hj : j ≤ n + 1) :
    (loadPolynomial μ fun ω => (M ω ∩ F).card).coeff j ≤
      capacityCoeff ((∑ e ∈ F, marginalMass μ M e) / q) q j := by
  have hμF : 0 ≤ ∑ e ∈ F, marginalMass μ M e :=
    Finset.sum_nonneg fun e _ => marginalMass_nonneg μ M h.prob.1 e
  rw [loadPolynomial_resource_coeff]
  by_cases hjr : j ≤ r
  · have hp := h.profile (indicator F) (fun e => by unfold indicator; split_ifs <;> norm_num) j hjr
    rwa [lawIntensity_indicator, ← capacityCoeff_eq_profile _ q hq] at hp
  · rw [h.vanish _ j (by omega)]
    exact capacityCoeff_nonneg _ q j n (div_nonneg hμF hq.le) hj hn

/-- Integer rounding of the stage profile, valid in every degree. -/
theorem FactorialReserve.stage_binomial {μ : Ω → ℝ} {M : Ω → Finset ι} {q : ℝ} {r N : ℕ}
    (h : FactorialReserve μ M (1 / q) r) (hq : 0 < q) (hrq : (r : ℝ) ≤ q) (hqN : q ≤ N)
    (F : Finset ι) (j : ℕ) :
    (loadPolynomial μ fun ω => (M ω ∩ F).card).coeff j ≤
      ((1 + C ((∑ e ∈ F, marginalMass μ M e) / N) * X : ℝ[X]) ^ N).coeff j := by
  have hμF : 0 ≤ ∑ e ∈ F, marginalMass μ M e :=
    Finset.sum_nonneg fun e _ => marginalMass_nonneg μ M h.prob.1 e
  have hN : (0 : ℝ) < N := hq.trans_le hqN
  rw [loadPolynomial_resource_coeff, binomialPolynomial_coeff]
  by_cases hjr : j ≤ r
  · have hp := h.profile (indicator F) (fun e => by unfold indicator; split_ifs <;> norm_num) j hjr
    rw [lawIntensity_indicator] at hp
    have hjq : (j : ℝ) ≤ q := (by exact_mod_cast hjr : (j : ℝ) ≤ r).trans hrq
    have hmono := degreeProfile_antitone_parameter (1 / q) (1 / N) j (by positivity)
      (one_div_le_one_div_of_le hq hqN) (by rw [mul_one_div]; exact (div_le_one hq).mpr hjq)
    refine hp.trans ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans (le_of_eq ?_))
    rw [← capacityCoeff_eq_profile _ _ hN, capacityCoeff]
    have hfall : ∏ a ∈ Finset.range j, ((N : ℝ) - a) = (j.factorial : ℝ) * N.choose j := by
      have hd := Nat.descFactorial_eq_prod_range N j
      have hjN : j ≤ N := by exact_mod_cast hjq.trans hqN
      have : (N.descFactorial j : ℝ) = ∏ a ∈ Finset.range j, ((N : ℝ) - a) := by
        rw [hd, Nat.cast_prod]
        exact Finset.prod_congr rfl fun a ha => by
          rw [Nat.cast_sub ((Finset.mem_range.mp ha).le.trans hjN)]
      rw [← this]
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N j
    have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [hfall]; field_simp
  · rw [h.vanish _ j (by omega)]
    positivity

end PoissonReserve.Paper1
