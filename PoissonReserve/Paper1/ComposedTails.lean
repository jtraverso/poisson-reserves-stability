module

public import PoissonReserve.Paper1.Stages

/-!
# P11 in final form: factorial moments and tails of the composed load
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1

variable {Ω S ι : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι]
variable (κ : ℕ → S → Ω → ℝ) (next : ℕ → S → Ω → S)
  (M : ℕ → S → Ω → Finset ι) (F : ℕ → S → Finset ι)

/-- Proposition 1. Stages with deterministic capacities `q i` and intensities `lam i`,
possibly depending on all the past, compose with the rounded capacities `N i`. -/
theorem composed_binomial_moment (q lam : ℕ → ℝ) (r N : ℕ → ℕ)
    (hres : ∀ i s, FactorialReserve (κ i s) (M i s) (1 / q i) (r i))
    (hq : ∀ i, 0 < q i) (hrq : ∀ i, (r i : ℝ) ≤ q i) (hqN : ∀ i, q i ≤ N i)
    (hlam : ∀ i s, ∑ e ∈ F i s, marginalMass (κ i s) (M i s) e = lam i)
    (m : ℕ) (s : S) (j : ℕ) :
    (loadPolynomial (pathWeight κ next m 0 s)
      (pathLoad next (fun i s ω => (M i s ω ∩ F i s).card) m 0 s)).coeff j ≤
      ((∑ l ∈ Finset.range m, N l).choose j : ℝ) *
        ((∑ l ∈ Finset.range m, lam l) / ((∑ l ∈ Finset.range m, N l : ℕ) : ℝ)) ^ j := by
  have hκ : ∀ i s ω, 0 ≤ κ i s ω := fun i s => (hres i s).prob.1
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => by
    rw [← hlam i s]; exact Finset.sum_nonneg fun e _ => marginalMass_nonneg _ _ (hκ i s) e
  have hN : ∀ i, 0 < N i := fun i => by exact_mod_cast (hq i).trans_le (hqN i)
  have h := futureLoad_le_prod κ next (fun i s ω => (M i s ω ∩ F i s).card) j hκ
    (fun i => (1 + C (lam i / N i) * X) ^ N i)
    (fun i k _ => by
      rw [binomialPolynomial_coeff]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (hlam0 i) (Nat.cast_nonneg _)) k))
    (fun i s k _ => by
      have := (hres i s).stage_binomial (hq i) (hrq i) (hqN i) (F i s) k
      rwa [hlam i s] at this) m 0 s j le_rfl
  rw [futureLoad_eq_loadPolynomial] at h
  simp only [Nat.zero_add] at h
  exact h.trans (binomialProduct_coeff_le _ N lam (fun a _ => hN a) (fun a _ => hlam0 a) j)

/-- Common rate, no rounding: capacities `q i` add up exactly in the admissible degrees. -/
theorem composed_common_rate_moment (q lam : ℕ → ℝ) (r : ℕ → ℕ) (ρ : ℝ)
    (hres : ∀ i s, FactorialReserve (κ i s) (M i s) (1 / q i) (r i))
    (hq : ∀ i, 0 < q i)
    (hlam : ∀ i s, ∑ e ∈ F i s, marginalMass (κ i s) (M i s) e = lam i)
    (hρ : ∀ i, lam i = ρ * q i)
    (m : ℕ) (hm : 0 < m) (s : S) (j : ℕ) (hj : ∀ i, (j : ℝ) - 1 ≤ q i) :
    (loadPolynomial (pathWeight κ next m 0 s)
      (pathLoad next (fun i s ω => (M i s ω ∩ F i s).card) m 0 s)).coeff j ≤
      (∑ l ∈ Finset.range m, lam l) ^ j / (j.factorial : ℝ) *
        degreeProfile (1 / ∑ l ∈ Finset.range m, q l) j := by
  have hκ : ∀ i s ω, 0 ≤ κ i s ω := fun i s => (hres i s).prob.1
  have hρ0 : 0 ≤ ρ := by
    have h0 : 0 ≤ lam 0 := by
      rw [← hlam 0 s]; exact Finset.sum_nonneg fun e _ => marginalMass_nonneg _ _ (hκ 0 s) e
    rw [hρ 0] at h0
    exact nonneg_of_mul_nonneg_left h0 (hq 0)
  have hn : ∀ i, ((j - 1 : ℕ) : ℝ) ≤ q i := fun i => by
    rcases j with _ | j
    · simpa using (hq i).le
    · have := hj i; push_cast at this ⊢; simpa using this
  have hstage : ∀ i s, ∀ k ≤ (j - 1) + 1,
      (loadPolynomial (κ i s) fun ω => (M i s ω ∩ F i s).card).coeff k ≤
        capacityCoeff ρ (q i) k := fun i s k hk => by
    have := (hres i s).stage_capacity (hq i) (F i s) (j - 1) (hn i) k hk
    rwa [hlam i s, hρ i, mul_div_cancel_right₀ _ (hq i).ne'] at this
  have h := futureLoad_common_rate κ next (fun i s ω => (M i s ω ∩ F i s).card) (j - 1) hκ ρ hρ0 q
    hn hstage m 0 s j (by omega)
  rw [futureLoad_eq_loadPolynomial] at h
  simp only [Nat.zero_add] at h
  have hQ : 0 < ∑ l ∈ Finset.range m, q l :=
    Finset.sum_pos (fun i _ => hq i) ⟨0, Finset.mem_range.mpr hm⟩
  have hrate : ρ = (∑ l ∈ Finset.range m, lam l) / ∑ l ∈ Finset.range m, q l := by
    rw [eq_div_iff hQ.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hρ i).symm
  rw [hrate, capacityCoeff_eq_profile _ _ hQ] at h
  exact h

/-- Tail of the composed load under a common rate. -/
theorem composed_common_rate_tail (q lam : ℕ → ℝ) (r : ℕ → ℕ) (ρ : ℝ)
    (hres : ∀ i s, FactorialReserve (κ i s) (M i s) (1 / q i) (r i))
    (hq : ∀ i, 0 < q i)
    (hlam : ∀ i s, ∑ e ∈ F i s, marginalMass (κ i s) (M i s) e = lam i)
    (hρ : ∀ i, lam i = ρ * q i)
    (m : ℕ) (hm : 0 < m) (s : S) (k j : ℕ) (hjk : j ≤ k) (hj : ∀ i, (j : ℝ) - 1 ≤ q i) :
    eventMass (pathWeight κ next m 0 s)
        (fun ω => k ≤ pathLoad next (fun i s ω => (M i s ω ∩ F i s).card) m 0 s ω) ≤
      (∑ l ∈ Finset.range m, lam l) ^ j / (j.factorial : ℝ) *
        degreeProfile (1 / ∑ l ∈ Finset.range m, q l) j / (k.choose j : ℝ) :=
  (load_tail _ (pathWeight_nonneg κ next (fun i s => (hres i s).prob.1) m 0 s) _ k j hjk).trans
    (div_le_div_of_nonneg_right
      (composed_common_rate_moment κ next M F q lam r ρ hres hq hlam hρ m hm s j hj)
      (Nat.cast_nonneg _))

end PoissonReserve.Paper1
