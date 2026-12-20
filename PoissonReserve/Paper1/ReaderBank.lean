module

public import PoissonReserve.Paper1.ReaderChecks
public import PoissonReserve.PhysicalCardinality

/-!
# P4: the bank charge in the reader's variables (R032 §2, R039)

With `q = (7 S₀ - 2)/(2 S₀)`, `u₀ = (197/528)/q² + (10/9)/(S₀ q³)`, `u₁ = (115/72)/q³`,
`x = 1/s`, `t = (j-1)/s`: whenever `S₀ ≤ s` and `7 s ≤ 2 d + 2` (`physical_block_vertex_count`),
`bankLoss d j ≤ x² (u₀ + u₁ t)` and, for `j ≤ 2 s`, `bankLoss d j ≤ (u₀ + 2 u₁)/S₀²`.
-/

@[expose] public section


namespace PoissonReserve.Paper1

theorem bankLoss_reader (S0 s d : ℝ) (j : ℕ) (hS0 : 1 ≤ S0) (hs : S0 ≤ s) (hd : 7 * s ≤ 2 * d + 2)
    (hj : 1 ≤ j) :
    let q := (7 * S0 - 2) / (2 * S0)
    bankLoss d j ≤ (1 / s) ^ 2 *
      ((197 / 528) / q ^ 2 + (10 / 9) / (S0 * q ^ 3) + (115 / 72) / q ^ 3 * (((j : ℝ) - 1) / s)) := by
  intro q
  have hs0 : 0 < s := by linarith
  have hq : 0 < q := by
    show 0 < (7 * S0 - 2) / (2 * S0); apply div_pos <;> linarith
  have hqs : q * s ≤ d := by
    have e : q * s = (7 * s - 2 * (s / S0)) / 2 := by
      show (7 * S0 - 2) / (2 * S0) * s = _; field_simp
    have : 1 ≤ s / S0 := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [e]; linarith
  have hqs0 : 0 < q * s := by positivity
  have hd0 : 0 < d := by linarith
  have h2 : 1 / d ^ 2 ≤ 1 / (q * s) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hqs0.le hqs 2)
  have h3 : 1 / d ^ 3 ≤ 1 / (q * s) ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hqs0.le hqs 3)
  have hj1 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hc : 0 ≤ 115 / 72 * ((j : ℝ) - 1) + 10 / 9 := by positivity
  unfold bankLoss
  have e1 : (197 : ℝ) / 528 / d ^ 2 = 197 / 528 * (1 / d ^ 2) := by ring
  have e2 : (115 / 72 * ((j : ℝ) - 1) + 10 / 9) / d ^ 3 =
      (115 / 72 * ((j : ℝ) - 1) + 10 / 9) * (1 / d ^ 3) := by ring
  rw [e1, e2]
  have hb1 : 197 / 528 * (1 / d ^ 2) ≤ 197 / 528 * (1 / (q * s) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hb2 : (115 / 72 * ((j : ℝ) - 1) + 10 / 9) * (1 / d ^ 3) ≤
      (115 / 72 * ((j : ℝ) - 1) + 10 / 9) * (1 / (q * s) ^ 3) :=
    mul_le_mul_of_nonneg_left h3 hc
  have hb3 : 10 / 9 * (1 / (q * s) ^ 3) ≤ 10 / 9 * (1 / (S0 * q ^ 3 * s ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply one_div_le_one_div_of_le (by positivity)
    have : S0 * q ^ 3 * s ^ 2 ≤ s * q ^ 3 * s ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
    nlinarith
  have e3 : (1 / s) ^ 2 * ((197 / 528) / q ^ 2 + (10 / 9) / (S0 * q ^ 3) +
      (115 / 72) / q ^ 3 * (((j : ℝ) - 1) / s)) =
      197 / 528 * (1 / (q * s) ^ 2) + 10 / 9 * (1 / (S0 * q ^ 3 * s ^ 2)) +
        115 / 72 * ((j : ℝ) - 1) * (1 / (q * s) ^ 3) := by
    field_simp
  rw [e3]
  have e4 : (115 / 72 * ((j : ℝ) - 1) + 10 / 9) * (1 / (q * s) ^ 3) =
      115 / 72 * ((j : ℝ) - 1) * (1 / (q * s) ^ 3) + 10 / 9 * (1 / (q * s) ^ 3) := by ring
  linarith

/-- The reader's constant `C` dominates `1/(1 - bankLoss)` on `t ≤ 2`. -/
theorem bankLoss_C (S0 s A u0 u1 t : ℝ) (hS0 : 0 < S0) (hs : S0 ≤ s) (hu0 : 0 ≤ u0)
    (hu1 : 0 ≤ u1) (ht0 : 0 ≤ t) (ht : t ≤ 2) (hA0 : 0 ≤ A)
    (hA : A ≤ (1 / s) ^ 2 * (u0 + u1 * t)) (hden : (u0 + 2 * u1) / S0 ^ 2 < 1) :
    A < 1 ∧ 1 / (1 - A) ≤ 1 / (1 - (u0 + 2 * u1) / S0 ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hx : (1 / s) ^ 2 ≤ 1 / S0 ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hS0.le hs 2) |>.trans_eq'
      (by rw [one_div_pow])
  have hAm : A ≤ (u0 + 2 * u1) / S0 ^ 2 := by
    calc A ≤ (1 / s) ^ 2 * (u0 + u1 * t) := hA
      _ ≤ 1 / S0 ^ 2 * (u0 + 2 * u1) := by
          apply mul_le_mul hx (by nlinarith) (by positivity) (by positivity)
      _ = (u0 + 2 * u1) / S0 ^ 2 := by ring
  refine ⟨by linarith, ?_⟩
  apply one_div_le_one_div_of_le (by linarith) (by linarith)

end PoissonReserve.Paper1
