module

public import PoissonReserve.BankScalar


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

/-- A finite geometric tail, proved by induction without infinite series. -/
theorem finite_geometric_third_tail (f : ℕ → ℝ)
    (h0 : ∀ k, 0 ≤ f k) (hstep : ∀ k, 2 ≤ k → f (k+1) ≤ f k / 3)
    (n k : ℕ) (hk : 2 ≤ k) :
    (∑ i ∈ Finset.range n, f (k+i)) ≤ (3/2) * f k := by
  induction n generalizing k with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (h0 k)
  | succ n ih =>
      rw [Finset.sum_range_succ']
      have htail : (∑ i ∈ Finset.range n, f (k+(i+1))) ≤ (3/2) * f (k+1) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k+1) (by omega)
      have hs := hstep k hk
      simp only [Nat.add_zero]
      linarith

def oddBinomialTerm (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (2 / (2*(n : ℝ)-1)) ^ k

theorem oddBinomialTerm_nonneg (n k : ℕ) (hn : 1 ≤ n) : 0 ≤ oddBinomialTerm n k := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 2*(n : ℝ)-1 := by linarith
  unfold oddBinomialTerm
  positivity

theorem oddBinomialTerm_step (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    oddBinomialTerm n (k+1) ≤ oddBinomialTerm n k / 3 := by
  by_cases hkn : k ≤ n
  · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hden : 0 < 2*(n : ℝ)-1 := by linarith
    have hsub : ((n-k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn
    have hchoose : (n.choose (k+1) : ℝ) * ((k : ℝ)+1) =
        (n.choose k : ℝ) * ((n-k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have hrec : ((k : ℝ)+1) * oddBinomialTerm n (k+1) =
        oddBinomialTerm n k * (((n : ℝ)-k) * (2 / (2*(n : ℝ)-1))) := by
      unfold oddBinomialTerm
      rw [pow_succ]
      rw [hsub] at hchoose
      nlinarith [congrArg (fun x : ℝ => x * (2 / (2*(n : ℝ)-1)) ^ k *
        (2 / (2*(n : ℝ)-1))) hchoose]
    have hfactor : ((n : ℝ)-k) * (2 / (2*(n : ℝ)-1)) ≤ 1 := by
      rw [← mul_div_assoc]
      apply (div_le_one hden).mpr
      linarith
    have hm := mul_le_mul_of_nonneg_left hfactor (oddBinomialTerm_nonneg n k hn)
    have hnext := oddBinomialTerm_nonneg n (k+1) hn
    nlinarith
  · have hnk : n < k := by omega
    simp [oddBinomialTerm, Nat.choose_eq_zero_of_lt hnk,
      Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

theorem oddBinomialTerm_one (n : ℕ) (hn : 3 ≤ n) : oddBinomialTerm n 1 ≤ 6/5 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [oddBinomialTerm, Nat.choose_one_right, pow_one]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : 0 < 2*(n : ℝ)-1)).mpr
  linarith

theorem oddBinomialTerm_two (n : ℕ) (hn : 1 ≤ n) : oddBinomialTerm n 2 ≤ 1/2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hchoose : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ)-1) := by
    have hh := Nat.choose_succ_right_eq n 1
    exact_mod_cast (by simpa using hh : n.choose 2 * 2 = n * (n-1))
  unfold oddBinomialTerm
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 2*(n : ℝ)-1))).mpr
  nlinarith

theorem odd_successor_ratio_power (n : ℕ) (hn : 1 ≤ n) :
    (1 + 2/(2*(n : ℝ)-1)) ^ n ≤ 3 := by
  by_cases hn1 : n = 1
  · subst n
    norm_num
  by_cases hn2 : n = 2
  · subst n
    norm_num
  have hn3 : 3 ≤ n := by omega
  have htail := finite_geometric_third_tail (oddBinomialTerm n)
    (fun k => oddBinomialTerm_nonneg n k hn) (fun k hk => oddBinomialTerm_step n k hn hk) (n-1) 2 (by omega)
  have h1 := oddBinomialTerm_one n hn3
  have h2 := oddBinomialTerm_two n hn
  have hexp : (1 + 2/(2*(n : ℝ)-1)) ^ n = ∑ k ∈ Finset.range (n+1), oddBinomialTerm n k := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    simp [oddBinomialTerm, mul_comm]
  rw [hexp, show n+1 = 2+(n-1) by omega, Finset.sum_range_add]
  have hzero : oddBinomialTerm n 0 = 1 := by simp [oddBinomialTerm]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, hzero, zero_add]
  have htail' : (∑ x ∈ Finset.range (n-1), oddBinomialTerm n (2+x)) ≤ (3/2)*oddBinomialTerm n 2 := htail
  linarith

end PoissonReserve.R019
