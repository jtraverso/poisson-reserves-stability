module

public import PoissonReserve.BankAvoidanceAlgebra
public import PoissonReserve.RescueParameterBounds


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem bankAvoidance_le_one (n k : ℕ) (hk : k ≤ n) :
    bankAvoidance (2 * (n : ℝ) - 1) k ≤ 1 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
          have hres := bankAvoidance_nonneg n k (by omega)
          have hi := ih (n + 1) (by omega)
          have heq : 2 * ((n + 1 : ℕ) : ℝ) - 1 - 2 = 2 * (n : ℝ) - 1 := by
            push_cast
            ring
          rw [bankAvoidance_succ, heq]
          have hd : 0 ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) - 1) := by
            have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
            push_cast
            apply one_div_nonneg.mpr
            linarith
          linarith [mul_nonneg hd hres]

theorem bankAvoidance_union_bound (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    1 - (k : ℝ) / (2 * (n : ℝ) - 1) ≤ bankAvoidance (2 * (n : ℝ) - 1) k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
          have hres := bankAvoidance_le_one n k (by omega)
          have hi := ih (n + 1) (by omega) (by omega)
          have heq : 2 * ((n + 1 : ℕ) : ℝ) - 1 - 2 = 2 * (n : ℝ) - 1 := by
            push_cast
            ring
          have hd : 0 ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) - 1) := by
            have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
            push_cast
            apply one_div_nonneg.mpr
            linarith
          have hm := mul_le_mul_of_nonneg_left hres hd
          rw [bankAvoidance_succ, heq]
          push_cast
          push_cast at hi hm
          simp only [div_eq_mul_inv] at *
          nlinarith

theorem bankAvoidance_pos (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) :
    0 < bankAvoidance (2 * (n : ℝ) - 1) k := by
  have h := bankAvoidance_union_bound n k (by omega) hk
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hfrac : (k : ℝ) / (2 * (n : ℝ) - 1) < 1 := (div_lt_one hd).2 (by linarith)
  linarith

/-- A quantitative lower bound for the hazard of one additional disjoint edge.
The bank has `2(n+3)` vertices, hence odd parameter `d=2n+5`. -/
theorem bankAvoidance_hazard_core (n r : ℕ) (hr : r + 1 ≤ n + 3) :
    (1 / ((2 * (n : ℝ) + 5) + 2 * (r : ℝ) / ((2 * (n : ℝ) + 5) - 3))) *
        bankAvoidance (2 * (n : ℝ) + 5) r ≤
      (1 / (2 * (n : ℝ) + 5)) * bankAvoidance (2 * (n : ℝ) + 3) r := by
  let d : ℝ := 2 * (n : ℝ) + 5
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hd : 0 < d := by dsimp [d]; linarith
  have hdm : 0 < d - 2 := by dsimp [d]; linarith
  have hdt : 0 < d - 3 := by dsimp [d]; linarith
  have hden : 0 < d + 2 * (r : ℝ) / (d - 3) := by positivity
  have hparam : d - 2 = 2 * (n : ℝ) + 3 := by dsimp [d]; ring
  change (1 / (d + 2 * (r : ℝ) / (d - 3))) * bankAvoidance d r ≤ _
  rw [← hparam]
  cases r with
  | zero => simp [d]
  | succ k =>
      have hk : k ≤ n + 1 := by omega
      have hmono : bankAvoidance (d - 4) k ≤ bankAvoidance (d - 2) k := by
        convert bankAvoidance_mono_step (n + 1) k hk using 1 <;>
          congr 1 <;> dsimp [d] <;> push_cast <;> ring
      have hsmall : 2 * (k : ℝ) < d - 2 := by
        have hk' : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
        dsimp [d]
        linarith
      have hid := bankAvoidance_add_two (d - 2) k hsmall
      have heq : d - 2 + 2 = d := by ring
      have heq2 : d - 2 - 2 = d - 4 := by ring
      rw [heq, heq2] at hid
      have hrec : (d - 2) * bankAvoidance (d - 2) (k + 1) =
          (d - 2) * bankAvoidance (d - 2) k - bankAvoidance (d - 4) k := by
        rw [bankAvoidance_succ, heq2]
        field_simp
      have hbound : (d - 3) * bankAvoidance (d - 4) k ≤
          (d - 2) * bankAvoidance (d - 2) (k + 1) := by
        have hm := mul_le_mul_of_nonneg_left hmono hdm.le
        nlinarith
      have hgap : (d + 2 * ((k : ℝ) + 1) / (d - 3)) * bankAvoidance (d - 2) (k + 1) -
          d * bankAvoidance d (k + 1) =
          (2 * ((k : ℝ) + 1) / ((d - 2) * (d - 3))) *
            ((d - 2) * bankAvoidance (d - 2) (k + 1) -
              (d - 3) * bankAvoidance (d - 4) k) := by
        rw [hid]
        field_simp
        ring
      have hgap0 : 0 ≤ (d + 2 * ((k : ℝ) + 1) / (d - 3)) *
          bankAvoidance (d - 2) (k + 1) - d * bankAvoidance d (k + 1) := by
        rw [hgap]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hbound)
      have hdiv : bankAvoidance d (k + 1) /
          (d + 2 * ((k : ℝ) + 1) / (d - 3)) ≤ bankAvoidance (d - 2) (k + 1) / d := by
        apply (div_le_div_iff₀ (by positivity) hd).2
        nlinarith
      push_cast
      convert hdiv using 1 <;> ring

theorem bankAvoidance_hazard (n r : ℕ) (hn : 3 ≤ n) (hr : r + 1 ≤ n) :
    (1 / ((2 * (n : ℝ) - 1) + 2 * (r : ℝ) / ((2 * (n : ℝ) - 1) - 3))) *
        bankAvoidance (2 * (n : ℝ) - 1) r ≤
      (1 / (2 * (n : ℝ) - 1)) * bankAvoidance (2 * (n : ℝ) - 1 - 2) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := bankAvoidance_hazard_core m r (by omega)
  have heq : 2 * ((3 + m : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + 5 := by push_cast; ring
  have heq2 : 2 * (m : ℝ) + 5 - 2 = 2 * (m : ℝ) + 3 := by ring
  simpa only [heq, heq2] using h

theorem bankAvoidance_conditional_hazard (n r : ℕ) (hn : 3 ≤ n) (hr : r + 1 ≤ n) :
    1 / ((2 * (n : ℝ) - 1) + 2 * (r : ℝ) / ((2 * (n : ℝ) - 1) - 3)) ≤
      ((1 / (2 * (n : ℝ) - 1)) * bankAvoidance (2 * (n : ℝ) - 1 - 2) r) /
        bankAvoidance (2 * (n : ℝ) - 1) r := by
  exact (le_div_iff₀ (bankAvoidance_pos n r (by omega) (by omega))).2
    (bankAvoidance_hazard n r hn hr)

theorem repairHazard_reciprocal (d j : ℝ) (hd : 5 ≤ d) (hj : 1 ≤ j) :
    repairHazard d j = 1 / (d + 2 * (j - 1) / (d - 3)) := by
  have hd3 : 0 < d - 3 := by linarith
  have hA : 0 < d * (d - 3) + 2 * (j - 1) := by nlinarith
  unfold repairHazard rescueTransferA
  field_simp

theorem bankAvoidance_hazard_for_degree (n j r : ℕ) (hn : 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) (hr : r + 1 ≤ j) :
    repairHazard (2 * (n : ℝ) - 1) j * bankAvoidance (2 * (n : ℝ) - 1) r ≤
      (1 / (2 * (n : ℝ) - 1)) * bankAvoidance (2 * (n : ℝ) - 1 - 2) r := by
  let d : ℝ := 2 * (n : ℝ) - 1
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 5 ≤ d := by dsimp [d]; linarith
  have hd3 : 0 < d - 3 := by linarith
  have hden : 0 < d + 2 * (r : ℝ) / (d - 3) := by positivity
  have hr' : (r : ℝ) + 1 ≤ j := by exact_mod_cast hr
  have hdenle : d + 2 * (r : ℝ) / (d - 3) ≤ d + 2 * ((j : ℝ) - 1) / (d - 3) := by
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hd3.le)
  have hc : repairHazard d j ≤ 1 / (d + 2 * (r : ℝ) / (d - 3)) := by
    rw [repairHazard_reciprocal d j hd (by exact_mod_cast (show 1 ≤ j by omega))]
    exact one_div_le_one_div_of_le hden hdenle
  exact (mul_le_mul_of_nonneg_right hc (bankAvoidance_nonneg n r (by omega))).trans
    (bankAvoidance_hazard n r hn (by omega))

/-- Sequential avoidance with the degree-dependent reserve from note 049. -/
theorem bankAvoidance_le_survival_pow (n j k : ℕ) (hn : 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) (hk : k ≤ j) :
    bankAvoidance (2 * (n : ℝ) - 1) k ≤ repairSurvival (2 * (n : ℝ) - 1) j ^ k := by
  let d : ℝ := 2 * (n : ℝ) - 1
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 5 ≤ d := by dsimp [d]; linarith
  have hq := (repairSurvival_bounds d j hd (by exact_mod_cast hj)).1
  have hq0 : 0 ≤ repairSurvival d j := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
      have hi := ih (by omega)
      have hh := bankAvoidance_hazard_for_degree n j k hn hj hjn hk
      have hstep : bankAvoidance d (k + 1) ≤ repairSurvival d j * bankAvoidance d k := by
        rw [bankAvoidance_succ]
        unfold repairSurvival
        dsimp [d] at *
        linarith
      calc
        _ ≤ repairSurvival d j * bankAvoidance d k := hstep
        _ ≤ repairSurvival d j * repairSurvival d j ^ k := mul_le_mul_of_nonneg_left hi hq0
        _ = _ := by rw [pow_succ]; ring

/-- The smaller residual bank is controlled by the hazard of the original bank. -/
theorem bankAvoidance_residual_le_survival_pow (n r j k : ℕ) (hn : 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) (hk : k ≤ j) (hrk : r + k ≤ n) :
    bankAvoidance (2 * (n : ℝ) - 1 - 2 * (r : ℝ)) k ≤
      repairSurvival (2 * (n : ℝ) - 1) j ^ k := by
  have hr : r ≤ n := by omega
  have hparam : 2 * ((n - r : ℕ) : ℝ) - 1 = 2 * (n : ℝ) - 1 - 2 * (r : ℝ) := by
    rw [Nat.cast_sub hr]
    ring
  rw [← hparam]
  exact (bankAvoidance_mono (n-r) n k (by omega) (Nat.sub_le _ _)).trans
    (bankAvoidance_le_survival_pow n j k hn hj hjn hk)

end PoissonReserve.R019
