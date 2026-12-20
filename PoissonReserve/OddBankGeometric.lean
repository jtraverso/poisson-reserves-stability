module

public import PoissonReserve.OddProductPower
public import PoissonReserve.BankMixedAvoidance


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def oddProduct (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1)

theorem oddProduct_lower (n : ℕ) : ((2*(n : ℝ)-1)/3)^n ≤ oddProduct n := by
  induction n with
  | zero => simp [oddProduct]
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num [oddProduct, Finset.prod_range_succ]
      have hn : 1 ≤ n := by omega
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have ha : 0 ≤ (2*(n : ℝ)-1)/3 := by linarith
      have hc : 0 ≤ (2*(n : ℝ)+1)/3 := by linarith
      have hpow := odd_successor_ratio_power n hn
      have hid : (1+2/(2*(n : ℝ)-1))*((2*(n : ℝ)-1)/3) = (2*(n : ℝ)+1)/3 := by
        have hd : 2*(n : ℝ)-1 ≠ 0 := by linarith
        field_simp
        ring
      have hstep : ((2*(n : ℝ)+1)/3)^n ≤ 3*((2*(n : ℝ)-1)/3)^n := by
        have hm := mul_le_mul_of_nonneg_right hpow (pow_nonneg ha n)
        rw [← mul_pow, hid] at hm
        exact hm
      have hmul := mul_le_mul_of_nonneg_right hstep hc
      have hnext := mul_le_mul_of_nonneg_right ih (show 0 ≤ 2*(n : ℝ)+1 by linarith)
      rw [oddProduct, Finset.prod_range_succ]
      change ((2*((n+1 : ℕ) : ℝ)-1)/3)^(n+1) ≤ oddProduct n * (2*(n : ℝ)+1)
      push_cast
      rw [show 2*((n : ℝ)+1)-1 = 2*(n : ℝ)+1 by ring, pow_succ]
      nlinarith

theorem bankDenominator_odd_full (n : ℕ) : bankDenominator (2*(n : ℝ)-1) n = oddProduct n := by
  unfold bankDenominator oddProduct
  rw [← Finset.prod_range_reflect (fun i : ℕ => 2*(i : ℝ)+1) n]
  apply Finset.prod_congr rfl
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  ring

/-- A decreasing positive list with a geometric lower bound inherits it on every prefix. -/
theorem decreasing_prefix_geometric (f : ℕ → ℝ) (M : ℝ) (n r : ℕ)
    (hM : 0 < M) (hr : r ≤ n) (hf : ∀ i < n, 0 ≤ f i)
    (hmono : ∀ i k, i ≤ k → k < n → f k ≤ f i)
    (hfull : M^n ≤ ∏ i ∈ Finset.range n, f i) :
    M^r ≤ ∏ i ∈ Finset.range r, f i := by
  by_cases hall : ∀ i < r, M ≤ f i
  · calc
      M^r = ∏ _i ∈ Finset.range r, M := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hM.le)
        (fun i hi => hall i (Finset.mem_range.mp hi))
  · push Not at hall
    obtain ⟨i, hir, hfi⟩ := hall
    have hp : 0 ≤ ∏ k ∈ Finset.range r, f k :=
      Finset.prod_nonneg (fun k hk => hf k ((Finset.mem_range.mp hk).trans_le hr))
    have htail : (∏ k ∈ Finset.range (n-r), f (r+k)) ≤ M^(n-r) := by
      calc
        _ ≤ ∏ _k ∈ Finset.range (n-r), M := by
          apply Finset.prod_le_prod₀
          · intro k hk
            exact hf (r+k) (by have := Finset.mem_range.mp hk; omega)
          · intro k hk
            exact (hmono i (r+k) (by omega) (by have := Finset.mem_range.mp hk; omega)).trans hfi.le
        _ = _ := by simp
    have hsplit : (∏ k ∈ Finset.range n, f k) =
        (∏ k ∈ Finset.range r, f k) * ∏ k ∈ Finset.range (n-r), f (r+k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hr, Finset.prod_range_add]
    have hprod := mul_le_mul_of_nonneg_left htail hp
    have h := hfull.trans (hsplit ▸ hprod)
    have he : M^n = M^r*M^(n-r) := by rw [← pow_add, Nat.add_sub_of_le hr]
    rw [he] at h
    exact le_of_mul_le_mul_right h (pow_pos hM _)

theorem odd_bank_denominator_geometric (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) :
    ((2*(n : ℝ)-1)/3)^r ≤ bankDenominator (2*(n : ℝ)-1) r := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply decreasing_prefix_geometric (fun i => 2*(n : ℝ)-1-2*(i : ℝ)) _ n r
    (by linarith) hr
  · intro i hi
    have hiR : (i : ℝ)+1 ≤ n := by exact_mod_cast hi
    linarith
  · intro i k hik hkn
    have hiR : (i : ℝ) ≤ k := by exact_mod_cast hik
    linarith
  · change ((2*(n : ℝ)-1)/3)^n ≤ bankDenominator (2*(n : ℝ)-1) n
    rw [bankDenominator_odd_full]
    exact oddProduct_lower n

theorem odd_bankQ_geometric (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) :
    bankQ (2*(n : ℝ)-1) r ≤ (3/(2*(n : ℝ)-1))^r := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < (2*(n : ℝ)-1)/3 := by linarith
  have hden := odd_bank_denominator_geometric n r hn hr
  have hpos : 0 < bankDenominator (2*(n : ℝ)-1) r := (pow_pos hm r).trans_le hden
  unfold bankQ
  have hinv := one_div_le_one_div_of_le (pow_pos hm r) hden
  have heq : 1 / (((2*(n : ℝ)-1)/3)^r) = (3/(2*(n : ℝ)-1))^r := by
    rw [← one_div_pow]
    congr 1
    field_simp
  rw [heq] at hinv
  exact hinv

end PoissonReserve.R019
