module

public import PoissonReserve.ProfileOptimization

/-!
# Coefficient profiles from the conditional contraction recurrence

The hypotheses are numerical recurrences for a positive finite coefficient
sequence. This module proves the factorial cancellation, the resulting linear
recurrence, and its degree profile. The contraction of the concrete inclusion
array and the cubic Hessian lemma remain separate obligations.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve.R018

theorem factorial_contraction_implies_ulc
    (a : ℕ → ℝ) (N : ℝ) (j : ℕ)
    (hrem : 0 < N - (j : ℝ))
    (hcontract : ((Nat.factorial j : ℝ) * a j) *
        ((Nat.factorial (j + 2) : ℝ) * a (j + 2)) ≤
      ((N - (j : ℝ) - 1) / (N - (j : ℝ))) *
        ((Nat.factorial (j + 1) : ℝ) * a (j + 1)) ^ 2) :
    ((j : ℝ) + 2) * (N - (j : ℝ)) * a j * a (j + 2) ≤
      ((j : ℝ) + 1) * (N - (j : ℝ) - 1) * a (j + 1) ^ 2 := by
  have hf : 0 < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hp : 0 < ((j : ℝ) + 1) * (Nat.factorial j : ℝ) ^ 2 :=
    mul_pos hj (sq_pos_of_pos hf)
  have hden := mul_le_mul_of_nonneg_right hcontract (le_of_lt hrem)
  have hcancel :
      (((N - (j : ℝ) - 1) / (N - (j : ℝ))) *
        ((Nat.factorial (j + 1) : ℝ) * a (j + 1)) ^ 2) * (N - (j : ℝ)) =
      (N - (j : ℝ) - 1) * ((Nat.factorial (j + 1) : ℝ) * a (j + 1)) ^ 2 := by
    field_simp
  rw [hcancel] at hden
  have hf1 : (Nat.factorial (j + 1) : ℝ) =
      ((j : ℝ) + 1) * (Nat.factorial j : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hf2 : (Nat.factorial (j + 2) : ℝ) =
      ((j : ℝ) + 2) * ((j : ℝ) + 1) * (Nat.factorial j : ℝ) := by
    rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hf1, hf2] at hden
  apply le_of_mul_le_mul_right (a := ((j : ℝ) + 1) * (Nat.factorial j : ℝ) ^ 2) _ hp
  convert hden using 1 <;> ring

theorem ulc_successor_linear_step (N j c a b next : ℝ)
    (hrem : 0 < N - j) (hrem1 : 0 ≤ N - j - 1)
    (ha : 0 < a) (hb : 0 ≤ b)
    (hulc : (j + 2) * (N - j) * a * next ≤ (j + 1) * (N - j - 1) * b ^ 2)
    (hprev : (j + 1) * b ≤ c * (N - j) * a) :
    (j + 2) * next ≤ c * (N - j - 1) * b := by
  have hfactor : 0 ≤ (N - j - 1) * b := mul_nonneg hrem1 hb
  have hcancel : 0 < (N - j) * a := mul_pos hrem ha
  apply le_of_mul_le_mul_right (a := (N - j) * a) _ hcancel
  calc
    ((j + 2) * next) * ((N - j) * a) =
        (j + 2) * (N - j) * a * next := by ring
    _ ≤ (j + 1) * (N - j - 1) * b ^ 2 := hulc
    _ = ((j + 1) * b) * ((N - j - 1) * b) := by ring
    _ ≤ (c * (N - j) * a) * ((N - j - 1) * b) :=
      mul_le_mul_of_nonneg_right hprev hfactor
    _ = (c * (N - j - 1) * b) * ((N - j) * a) := by ring

theorem ulc_factored_linear_recurrence
    (a : ℕ → ℝ) (N Λ : ℝ) (rank : ℕ)
    (hN : 0 < N) (hrank : (rank : ℝ) ≤ N)
    (ha0 : a 0 = 1) (ha1 : a 1 = Λ)
    (hpos : ∀ j ≤ rank, 0 < a j)
    (hulc : ∀ j, j + 2 ≤ rank →
      ((j : ℝ) + 2) * (N - (j : ℝ)) * a j * a (j + 2) ≤
        ((j : ℝ) + 1) * (N - (j : ℝ) - 1) * a (j + 1) ^ 2) :
    ∀ j < rank, ((j : ℝ) + 1) * a (j + 1) ≤
      (Λ / N) * (N - (j : ℝ)) * a j := by
  intro j
  induction j with
  | zero =>
      intro _
      simp only [Nat.cast_zero, zero_add, sub_zero, one_mul, ha0, ha1, mul_one]
      exact le_of_eq (div_mul_cancel₀ Λ (ne_of_gt hN)).symm
  | succ j ih =>
      intro hj
      have hj2 : j + 2 ≤ rank := by omega
      have hjrank : j < rank := by omega
      have hjcast : (j : ℝ) < (rank : ℝ) := by exact_mod_cast hjrank
      have hj1cast : (j : ℝ) + 1 ≤ (rank : ℝ) := by
        exact_mod_cast (show j + 1 ≤ rank by omega)
      have hrem : 0 < N - (j : ℝ) := by linarith
      have hrem1 : 0 ≤ N - (j : ℝ) - 1 := by linarith
      have hs := ulc_successor_linear_step N (j : ℝ) (Λ / N)
        (a j) (a (j + 1)) (a (j + 2)) hrem hrem1
        (hpos j (by omega)) (le_of_lt (hpos (j + 1) (by omega)))
        (hulc j hj2) (ih hjrank)
      convert hs using 1 <;> push_cast <;> ring

theorem ulc_linear_recurrence
    (a : ℕ → ℝ) (N Λ : ℝ) (rank : ℕ)
    (hN : 0 < N) (hrank : (rank : ℝ) ≤ N)
    (ha0 : a 0 = 1) (ha1 : a 1 = Λ)
    (hpos : ∀ j ≤ rank, 0 < a j)
    (hulc : ∀ j, j + 2 ≤ rank →
      ((j : ℝ) + 2) * (N - (j : ℝ)) * a j * a (j + 2) ≤
        ((j : ℝ) + 1) * (N - (j : ℝ) - 1) * a (j + 1) ^ 2) :
    ∀ j < rank, ((j : ℝ) + 1) * a (j + 1) ≤
      Λ * (1 - (j : ℝ) / N) * a j := by
  intro j hj
  have h := ulc_factored_linear_recurrence a N Λ rank hN hrank ha0 ha1 hpos hulc j hj
  have hid : (Λ / N) * (N - (j : ℝ)) = Λ * (1 - (j : ℝ) / N) := by
    field_simp
  simpa only [hid] using h

theorem ulc_factorial_profile
    (a : ℕ → ℝ) (N Λ : ℝ) (rank : ℕ)
    (hN : 0 < N) (hΛ : 0 < Λ) (hrank : (rank : ℝ) ≤ N)
    (ha0 : a 0 = 1) (ha1 : a 1 = Λ)
    (hpos : ∀ j ≤ rank, 0 < a j)
    (hulc : ∀ j, j + 2 ≤ rank →
      ((j : ℝ) + 2) * (N - (j : ℝ)) * a j * a (j + 2) ≤
        ((j : ℝ) + 1) * (N - (j : ℝ) - 1) * a (j + 1) ^ 2) :
    ∀ j ≤ rank, (Nat.factorial j : ℝ) * a j ≤
      Λ ^ j * degreeProfile (1 / N) j := by
  have hc : 0 ≤ Λ / N := le_of_lt (div_pos hΛ hN)
  have hcapacity : (rank : ℝ) * (Λ / N) ≤ Λ := by
    calc
      (rank : ℝ) * (Λ / N) ≤ N * (Λ / N) := mul_le_mul_of_nonneg_right hrank hc
      _ = Λ := by field_simp
  have hstep : ∀ j < rank, ((j : ℝ) + 1) * a (j + 1) ≤
      (Λ - (j : ℝ) * (Λ / N)) * a j := by
    intro j hj
    have h := ulc_factored_linear_recurrence a N Λ rank hN hrank ha0 ha1 hpos hulc j hj
    have hid : (Λ / N) * (N - (j : ℝ)) = Λ - (j : ℝ) * (Λ / N) := by
      field_simp
    simpa only [hid] using h
  have hratio : (Λ / N) / Λ = 1 / N := by field_simp
  have h := Optimization.factorial_profile_from_recurrence a Λ (Λ / N) rank
    hΛ hc hcapacity ha0 hstep
  simpa only [hratio] using h

theorem ulc_coefficient_profile
    (a : ℕ → ℝ) (N Λ : ℝ) (rank : ℕ)
    (hN : 0 < N) (hΛ : 0 < Λ) (hrank : (rank : ℝ) ≤ N)
    (ha0 : a 0 = 1) (ha1 : a 1 = Λ)
    (hpos : ∀ j ≤ rank, 0 < a j)
    (hulc : ∀ j, j + 2 ≤ rank →
      ((j : ℝ) + 2) * (N - (j : ℝ)) * a j * a (j + 2) ≤
        ((j : ℝ) + 1) * (N - (j : ℝ) - 1) * a (j + 1) ^ 2) :
    ∀ j ≤ rank, a j ≤ (Λ ^ j / (Nat.factorial j : ℝ)) * degreeProfile (1 / N) j := by
  intro j hj
  have hf : 0 < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h := ulc_factorial_profile a N Λ rank hN hΛ hrank ha0 ha1 hpos hulc j hj
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hf).2
  simpa only [mul_comm] using h

theorem factorial_contraction_profile
    (a : ℕ → ℝ) (N Λ : ℝ) (rank : ℕ)
    (hN : 0 < N) (hΛ : 0 < Λ) (hrank : (rank : ℝ) ≤ N)
    (ha0 : a 0 = 1) (ha1 : a 1 = Λ)
    (hpos : ∀ j ≤ rank, 0 < a j)
    (hcontract : ∀ j, j + 2 ≤ rank →
      ((Nat.factorial j : ℝ) * a j) * ((Nat.factorial (j + 2) : ℝ) * a (j + 2)) ≤
      ((N - (j : ℝ) - 1) / (N - (j : ℝ))) *
        ((Nat.factorial (j + 1) : ℝ) * a (j + 1)) ^ 2) :
    ∀ j ≤ rank, (Nat.factorial j : ℝ) * a j ≤
      Λ ^ j * degreeProfile (1 / N) j := by
  apply ulc_factorial_profile a N Λ rank hN hΛ hrank ha0 ha1 hpos
  intro j hj
  have hjcast : (j : ℝ) < (rank : ℝ) := by exact_mod_cast (show j < rank by omega)
  have hrem : 0 < N - (j : ℝ) := by linarith
  exact factorial_contraction_implies_ulc a N j hrem (hcontract j hj)

end PoissonReserve.R018
