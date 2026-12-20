module

public import PoissonReserve.OddBankGeometric
public import PoissonReserve.RescueInfiniteTransfer


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem bankQ_le_three_div (d r : ℕ) (hd : 1 ≤ d) (hodd : d % 2 = 1)
    (hr : 2*r ≤ d+1) : bankQ (d : ℝ) r ≤ (3/(d : ℝ))^r := by
  let n := (d+1)/2
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hrn : r ≤ n := by dsimp [n]; omega
  have heqN : 2*n = d+1 := by dsimp [n]; omega
  have heq : 2*(n : ℝ)-1 = d := by
    have hh : 2*(n : ℝ) = (d : ℝ)+1 := by exact_mod_cast heqN
    linarith
  simpa only [heq] using odd_bankQ_geometric n r hn hrn

theorem bankQ_le_last_denominator (d : ℝ) (j r : ℕ)
    (hphysical : 2*(j : ℝ) ≤ d+1) (hr : r ≤ j) :
    bankQ d r ≤ (1/(d-2*(j : ℝ)+2))^r := by
  have hL : 0 < d-2*(j : ℝ)+2 := by linarith
  have hden : (d-2*(j : ℝ)+2)^r ≤ bankDenominator d r := by
    unfold bankDenominator
    calc
      _ = ∏ _i ∈ Finset.range r, (d-2*(j : ℝ)+2) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => hL.le)
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        have hiR : (i : ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
        linarith
  unfold bankQ
  have h := one_div_le_one_div_of_le (pow_pos hL r) hden
  rw [← one_div_pow] at h
  exact h

theorem bankQ_le_coarse_trigger (d j r : ℕ) (hd : 1 ≤ d) (hodd : d % 2 = 1)
    (hphysical : 2*j ≤ d+1) (hr : r ≤ j) :
    bankQ (d : ℝ) r ≤ rescueCoarseTrigger d j ^ r := by
  have hphys : 2*(j : ℝ) ≤ d+1 := by exact_mod_cast hphysical
  have hfirst := bankQ_le_last_denominator d j r hphys hr
  have hsecond := bankQ_le_three_div d r hd hodd (by omega)
  unfold rescueCoarseTrigger
  by_cases hh : 1/((d : ℝ)-2*j+2) ≤ 3/d
  · rw [min_eq_left hh]
    exact hfirst
  · rw [min_eq_right (le_of_not_ge hh)]
    exact hsecond

end PoissonReserve.R019
