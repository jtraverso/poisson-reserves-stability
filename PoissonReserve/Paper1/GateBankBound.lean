module

public import PoissonReserve.Paper1.GateTilt
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Size of the gate-aware bank factor (P2, estimate (8) of R027)
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1
open R019

/-- Second-order majorant of the grouped polynomial. -/
def pairAmount (α : ℝ) (j : ℕ) : ℝ := α ^ 2 * j * (j - 1) / 2 + α * (1 - α) * j / 2

theorem pairAmount_nonneg {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ pairAmount α j := by
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : 0 ≤ (j : ℝ) - 1 := by linarith
  have h2 : 0 ≤ 1 - α := by linarith
  unfold pairAmount
  positivity

def secondMajorant (α θ : ℝ) (j m : ℕ) : ℝ[X] :=
  1 + C (j * (α * θ)) * X + C (pairAmount α j * θ ^ 2) * (X ^ 2 * (1 + C θ * X) ^ m)

theorem PLE.of_sub {p q : ℝ[X]} (h : PLE 0 (q - p)) : PLE p q := by
  intro k
  have := h k
  rw [coeff_zero, coeff_sub] at this
  linarith

theorem one_le_single_pow {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) : PLE 1 ((1 + C θ * X) ^ n) := by
  simpa using (one_le_single hθ).pow PLE.one_nonneg n

theorem secondMajorant_nonneg {α θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) {j : ℕ}
    (hj : 1 ≤ j) (m : ℕ) : PLE 0 (secondMajorant α θ j m) :=
  (single_nonneg (by positivity)).add_nonneg
    ((PLE.C_nonneg (mul_nonneg (pairAmount_nonneg hα hα1 hj) (sq_nonneg θ))).mul_nonneg
      ((PLE.X_nonneg.pow_nonneg 2).mul_nonneg ((single_nonneg hθ).pow_nonneg m)))

theorem secondMajorant_double {α θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) {j : ℕ}
    (hj : 1 ≤ j) (m : ℕ) :
    PLE (secondMajorant α θ j m * (1 + C (2 * α * θ) * X + C (α * θ ^ 2) * X ^ 2))
      (secondMajorant α θ (j + 2) (m + 2)) := by
  have hA := pairAmount_nonneg hα hα1 hj
  have hX2 : PLE 0 (X ^ 2 : ℝ[X]) := PLE.X_nonneg.pow_nonneg 2
  have hE : PLE 0 ((1 + C θ * X : ℝ[X]) ^ m) := (single_nonneg hθ).pow_nonneg m
  have hexp : PLE 0 ((1 + C θ * X : ℝ[X]) ^ m - 1) := by
    have := one_le_single_pow hθ m
    intro k; rw [coeff_zero, coeff_sub]; linarith [this k]
  apply PLE.of_sub
  have hp : ((j + 2 : ℕ) : ℝ) = j + 2 := by push_cast; ring
  have hpair : pairAmount α (j + 2) = pairAmount α j + (α + 2 * j * α ^ 2) := by
    unfold pairAmount; rw [hp]; ring
  have e : secondMajorant α θ (j + 2) (m + 2) -
      secondMajorant α θ j m * (1 + C (2 * α * θ) * X + C (α * θ ^ 2) * X ^ 2) =
      C (pairAmount α j * θ ^ 2) * (X ^ 2 * ((1 + C θ * X) ^ m *
        (C (2 * (1 - α) * θ) * X + C ((1 - α) * θ ^ 2) * X ^ 2))) +
      (C ((α + 2 * j * α ^ 2) * θ ^ 2) * (X ^ 2 * (((1 + C θ * X) ^ m - 1) * (1 + C θ * X) ^ 2)) +
      X ^ 2 * (C (θ ^ 3 * (2 * α + 3 * j * α ^ 2)) * X +
        C ((α + 2 * j * α ^ 2) * θ ^ 4) * X ^ 2)) := by
    unfold secondMajorant
    rw [hpair, hp]
    simp only [C_mul, C_pow, C_add, C_sub, C_1, show (C (2 : ℝ) : ℝ[X]) = 2 from rfl,
      show (C (3 : ℝ) : ℝ[X]) = 3 from rfl]
    ring
  rw [e]
  have h1 : 0 ≤ 1 - α := by linarith
  refine PLE.add_nonneg ((PLE.C_nonneg (by positivity)).mul_nonneg (hX2.mul_nonneg
    (hE.mul_nonneg (((PLE.C_nonneg (by positivity)).mul_nonneg PLE.X_nonneg).add_nonneg
      ((PLE.C_nonneg (by positivity)).mul_nonneg hX2))))) (PLE.add_nonneg
    ((PLE.C_nonneg (by positivity)).mul_nonneg (hX2.mul_nonneg
      (hexp.mul_nonneg ((single_nonneg hθ).pow_nonneg 2))))
    (hX2.mul_nonneg (((PLE.C_nonneg (by positivity)).mul_nonneg PLE.X_nonneg).add_nonneg
      ((PLE.C_nonneg (by positivity)).mul_nonneg hX2))))

theorem secondMajorant_single {α θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) {j : ℕ}
    (hj : 1 ≤ j) (m : ℕ) :
    PLE (secondMajorant α θ j m * (1 + C (α * θ) * X)) (secondMajorant α θ (j + 1) (m + 1)) := by
  have hA := pairAmount_nonneg hα hα1 hj
  have hX2 : PLE 0 (X ^ 2 : ℝ[X]) := PLE.X_nonneg.pow_nonneg 2
  have hE : PLE 0 ((1 + C θ * X : ℝ[X]) ^ m) := (single_nonneg hθ).pow_nonneg m
  have hexp : PLE 0 ((1 + C θ * X : ℝ[X]) ^ (m + 1) - 1) := by
    have := one_le_single_pow hθ (m + 1)
    intro k; rw [coeff_zero, coeff_sub]; linarith [this k]
  apply PLE.of_sub
  have hp : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
  have hpair : pairAmount α (j + 1) = pairAmount α j + (j * α ^ 2 + α * (1 - α) / 2) := by
    unfold pairAmount; rw [hp]; ring
  have e : secondMajorant α θ (j + 1) (m + 1) - secondMajorant α θ j m * (1 + C (α * θ) * X) =
      C (pairAmount α j * θ ^ 2) * (X ^ 2 * ((1 + C θ * X) ^ m * (C ((1 - α) * θ) * X))) +
      (C (j * α ^ 2 * θ ^ 2) * (X ^ 2 * ((1 + C θ * X) ^ (m + 1) - 1)) +
        C (α * (1 - α) / 2 * θ ^ 2) * (X ^ 2 * (1 + C θ * X) ^ (m + 1))) := by
    unfold secondMajorant
    rw [hpair, hp]
    simp only [C_mul, C_pow, C_add, C_sub, C_1]
    ring
  rw [e]
  have h1 : 0 ≤ 1 - α := by linarith
  exact PLE.add_nonneg ((PLE.C_nonneg (by positivity)).mul_nonneg (hX2.mul_nonneg
    (hE.mul_nonneg ((PLE.C_nonneg (by positivity)).mul_nonneg PLE.X_nonneg))))
    (PLE.add_nonneg ((PLE.C_nonneg (by positivity)).mul_nonneg (hX2.mul_nonneg hexp))
      ((PLE.C_nonneg (by positivity)).mul_nonneg (hX2.mul_nonneg ((single_nonneg hθ).pow_nonneg _))))

theorem gatePoly_second {α θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) (m : ℕ) :
    PLE (gatePoly α θ (m + 2)) (secondMajorant α θ (m + 2) m) := by
  have heven : ∀ n, PLE (gatePoly α θ (2 * n + 2)) (secondMajorant α θ (2 * n + 2) (2 * n)) := by
    intro n
    induction n with
    | zero =>
      have e : gatePoly α θ (2 * 0 + 2) = secondMajorant α θ (2 * 0 + 2) (2 * 0) := by
        unfold gatePoly secondMajorant pairAmount
        norm_num
        ring
      rw [e]; exact PLE.refl _
    | succ n ih =>
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, show 2 * (n + 1) = 2 * n + 2 by ring,
        ← gatePoly_mul_double]
      exact (ih.mul (PLE.refl _) (gatePoly_nonneg hα hθ _)
        (double_nonneg (by positivity) (by positivity))).trans
        (secondMajorant_double hα hα1 hθ (by omega) _)
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · exact heven n
  · have e : gatePoly α θ (2 * n + 1 + 2) = gatePoly α θ (2 * n + 2) * (1 + C (α * θ) * X) := by
      unfold gatePoly
      rw [show (2 * n + 1 + 2) / 2 = n + 1 by omega, show (2 * n + 1 + 2) % 2 = 1 by omega,
        show (2 * n + 2) / 2 = n + 1 by omega, show (2 * n + 2) % 2 = 0 by omega]
      simp
    rw [e, show 2 * n + 1 + 2 = (2 * n + 2) + 1 by ring]
    exact ((heven n).mul (PLE.refl _) (gatePoly_nonneg hα hθ _)
      (single_nonneg (by positivity))).trans (secondMajorant_single hα hα1 hθ (by omega) _)

/-! ### Shifted binomial means of the bank sequence -/

theorem rescueBankRho_succ (d : ℝ) (j r : ℕ) (hd : 0 < d) (hphys : 2 * (j : ℝ) ≤ d + 1)
    (hr : r < j) : rescueBankRho d (r + 1) = rescueBankRho d r * (d / (d - 2 * r)) := by
  have hrj : (r : ℝ) + 1 ≤ j := by exact_mod_cast hr
  have hlast : 0 < d - 2 * r := by linarith
  have h := rescueBankRho_step d j r hd hphys hr
  have := hlast.ne'
  field_simp
  linarith

theorem diffEval_single_pow_succ (c : ℕ → ℝ) (r m : ℕ) (θ : ℝ) :
    diffEval c r ((1 + C θ * X) ^ (m + 1)) =
      (1 - θ) * diffEval c r ((1 + C θ * X) ^ m) + θ * diffEval c (r + 1) ((1 + C θ * X) ^ m) := by
  rw [pow_succ', ← diffEval_row]
  simp

theorem shifted_mean_bound (d : ℝ) (j : ℕ) (hd : 1 ≤ d) (hphys : 2 * (j : ℝ) ≤ d + 1) (m : ℕ) :
    ∀ r, r + m ≤ j → 0 ≤ diffEval (rescueBankRho d) r ((1 + C (1 / d) * X) ^ m) ∧
      (1 ≤ m → diffEval (rescueBankRho d) r ((1 + C (1 / d) * X) ^ m) ≤
        rescueBankRho d r * ((d - 2 * r + 1) / (d - 2 * r + 1 - m))) := by
  have hd0 : 0 < d := by linarith
  have hθ : 0 ≤ 1 / d := by positivity
  have hθ1 : 0 ≤ 1 - 1 / d := by
    rw [sub_nonneg]; exact (div_le_one hd0).2 hd
  have hρ : ∀ r ≤ j, 0 ≤ rescueBankRho d r := fun r hr =>
    div_nonneg (pow_nonneg hd0.le r) (bankDenominator_physical_pos d j r hd0 hphys hr).le
  induction m with
  | zero =>
    intro r hr
    refine ⟨?_, by omega⟩
    rw [pow_zero, diffEval_one]
    exact hρ r hr
  | succ m ih =>
    intro r hr
    have h0 := ih r (by omega)
    have h1 := ih (r + 1) (by omega)
    rw [diffEval_single_pow_succ]
    refine ⟨add_nonneg (mul_nonneg hθ1 h0.1) (mul_nonneg hθ h1.1), fun _ => ?_⟩
    have hR := hρ r (by omega)
    have hs := rescueBankRho_succ d j r hd0 hphys (by omega)
    have hrj : (r : ℝ) + (m + 1) ≤ j := by exact_mod_cast (show r + (m + 1) ≤ j by omega)
    have hD : 2 * (m : ℝ) + 1 ≤ d - 2 * r := by linarith
    set D := d - 2 * (r : ℝ) with hDdef
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hD0 : 0 < D := by norm_num at hD; linarith
      simp only [pow_zero, diffEval_one, hs]
      have e : (1 - 1 / d) * rescueBankRho d r + 1 / d * (rescueBankRho d r * (d / D)) =
          rescueBankRho d r * (1 - 1 / d + 1 / D) := by field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hR
      have e2 : (D + 1) / (D + 1 - ((0 + 1 : ℕ) : ℝ)) = 1 + 1 / D := by
        push_cast
        rw [add_sub_cancel_right]; field_simp
      rw [e2]; linarith
    · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have b0 := h0.2 hm
      have b1 := h1.2 hm
      have hD0 : 0 < D := by linarith
      have hDm : 0 < D - 1 - m := by linarith
      rw [hs] at b1
      have e1 : d - 2 * ((r + 1 : ℕ) : ℝ) = D - 2 := by rw [hDdef]; push_cast; ring
      rw [e1] at b1
      have b0' : (1 - 1 / d) * diffEval (rescueBankRho d) r ((1 + C (1 / d) * X) ^ m) ≤
          rescueBankRho d r * ((D + 1) / (D + 1 - m)) := by
        refine le_trans ?_ b0
        have := mul_nonneg hθ h0.1
        linarith
      have b1' := mul_le_mul_of_nonneg_left b1 hθ
      have e2 : 1 / d * (rescueBankRho d r * (d / D) * ((D - 2 + 1) / (D - 2 + 1 - m))) =
          rescueBankRho d r * ((D - 1) / (D * (D - 1 - m))) := by
        rw [show D - 2 + 1 - (m : ℝ) = D - 1 - m by ring, show D - 2 + 1 = D - 1 by ring]
        field_simp
      rw [e2] at b1'
      refine (add_le_add b0' b1').trans ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hR
      push_cast
      rw [show D + 1 - ((m : ℝ) + 1) = D - m by ring, div_add_div _ _ (by linarith) (by positivity),
        div_le_div_iff₀ (mul_pos (by linarith) (by positivity)) (by linarith)]
      have key : 0 ≤ (m : ℝ) * (D ^ 2 - 2 * D - 1 - m * (D - 1)) := by
        refine mul_nonneg (by linarith) ?_
        nlinarith
      nlinarith [key]

theorem diffEval_X_sq (c : ℕ → ℝ) (d : ℝ) (J : ℕ)
    (hc : ∀ r < J, d * (c (r + 1) - c r) = 2 * (r * c (r + 1))) (p : ℝ[X])
    (hp : p.natDegree + 2 ≤ J) :
    d * diffEval c 0 (X ^ 2 * p) = 2 * diffEval c 2 (derivative (X * p)) := by
  have e1 : diffEval c 0 (X ^ 2 * p) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * diffs c (k + 2) 0 := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, Finset.mul_sum]
    have : ∀ s : Finset ℕ, diffEval c 0 (∑ k ∈ s, X ^ 2 * (C (p.coeff k) * X ^ k)) =
        ∑ k ∈ s, p.coeff k * diffs c (k + 2) 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [diffEval]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, diffEval_add, ih,
          show (X ^ 2 * (C (p.coeff a) * X ^ a) : ℝ[X]) = Polynomial.monomial (a + 2) (p.coeff a) by
            rw [← C_mul_X_pow_eq_monomial]; ring, diffEval_monomial]
    exact this _
  have e2 : diffEval c 2 (derivative (X * p)) =
      ∑ k ∈ Finset.range (p.natDegree + 1), (k + 1) * (p.coeff k * diffs c k 2) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, Finset.mul_sum, derivative_sum]
    have : ∀ s : Finset ℕ, diffEval c 2 (∑ k ∈ s, derivative (X * (C (p.coeff k) * X ^ k))) =
        ∑ k ∈ s, ((k : ℝ) + 1) * (p.coeff k * diffs c k 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [diffEval]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, diffEval_add, ih,
          show (X * (C (p.coeff a) * X ^ a) : ℝ[X]) = Polynomial.monomial (a + 1) (p.coeff a) by
            rw [← C_mul_X_pow_eq_monomial]; ring, derivative_monomial, diffEval_monomial]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    exact this _
  rw [e1, e2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have h := diffs_recursion c d J hc k 0 (by omega)
  simp only [Nat.cast_zero, zero_mul, zero_add] at h
  rw [show d * (p.coeff k * diffs c (k + 2) 0) = p.coeff k * (d * diffs c (k + 2) 0) by ring, h]
  ring

/-- The second-order tail of the bank sequence, for every physical degree. -/
theorem bank_second_tail (d : ℝ) (m : ℕ) (hd : 13 ≤ d) (hphys : 2 * ((m + 2 : ℕ) : ℝ) ≤ d + 1) :
    diffEval (rescueBankRho d) 0 (X ^ 2 * (1 + C (1 / d) * X) ^ m) ≤ 1612 / 198 / d := by
  have hd0 : 0 < d := by linarith
  have hm2 : 2 * (m : ℝ) + 4 ≤ d + 1 := by push_cast at hphys; linarith
  have hdeg : ((1 + C (1 / d) * X : ℝ[X]) ^ m).natDegree ≤ m := by
    refine natDegree_pow_le.trans ?_
    have : (1 + C (1 / d) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    nlinarith
  have hid := diffEval_X_sq (rescueBankRho d) d (m + 2)
    (fun r hr => rescueBankRho_step d (m + 2) r hd0 hphys hr) _ (Nat.add_le_add_right hdeg 2)
  have hder : derivative (X * (1 + C (1 / d) * X : ℝ[X]) ^ m) =
      (1 + C (1 / d) * X) ^ m + C (m * (1 / d)) * (X * (1 + C (1 / d) * X) ^ (m - 1)) := by
    simp only [derivative_mul, derivative_X, derivative_pow, derivative_add, derivative_one,
      derivative_C, C_mul]
    simp
    ring
  rw [hder, diffEval_add, diffEval_C_mul, diffEval_X_mul] at hid
  have hρ2 : rescueBankRho d 2 = d / (d - 2) := by
    rw [rescueBankRho_succ d (m + 2) 1 hd0 hphys (by omega),
      rescueBankRho_succ d (m + 2) 0 hd0 hphys (by omega)]
    simp [rescueBankRho, bankDenominator]
    field_simp
  have hρ2b : rescueBankRho d 2 ≤ 13 / 11 := by
    rw [hρ2, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hρ20 : 0 ≤ rescueBankRho d 2 := by rw [hρ2]; exact div_nonneg hd0.le (by linarith)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, diffEval_one] at hid ⊢
    rw [le_div_iff₀ hd0]
    nlinarith
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have a1 := (shifted_mean_bound d (m + 2) (by linarith) hphys m 2 (by omega)).2 hm
    have g1 : (d - 2 * ((2 : ℕ) : ℝ) + 1) / (d - 2 * ((2 : ℕ) : ℝ) + 1 - m) ≤ 2 := by
      push_cast
      rw [div_le_iff₀ (by linarith)]; linarith
    have a1' : diffEval (rescueBankRho d) 2 ((1 + C (1 / d) * X) ^ m) ≤ 26 / 11 := by
      refine a1.trans ((mul_le_mul hρ2b g1 ?_ (by norm_num)).trans (by norm_num))
      push_cast
      exact div_nonneg (by linarith) (by linarith)
    have a0 := (shifted_mean_bound d (m + 2) (by linarith) hphys (m - 1) 2 (by omega)).1
    have hρ3 : rescueBankRho d 3 ≤ 169 / 99 := by
      have h3 := rescueBankRho_succ d (m + 2) 2 hd0 hphys (by omega)
      push_cast at h3
      rw [show (3 : ℕ) = 2 + 1 from rfl, h3]
      have : d / (d - 2 * 2) ≤ 13 / 9 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      refine (mul_le_mul hρ2b this (div_nonneg hd0.le (by linarith)) (by norm_num)).trans (by norm_num)
    have a2 : diffEval (rescueBankRho d) 3 ((1 + C (1 / d) * X) ^ (m - 1)) ≤ 338 / 99 := by
      rcases Nat.eq_zero_or_pos (m - 1) with h | h
      · rw [h, pow_zero, diffEval_one]; linarith
      · have b := (shifted_mean_bound d (m + 2) (by linarith) hphys (m - 1) 3 (by omega)).2 h
        have hc : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; simp
        rw [hc] at b
        have g : (d - 2 * ((3 : ℕ) : ℝ) + 1) / (d - 2 * ((3 : ℕ) : ℝ) + 1 - (m - 1)) ≤ 2 := by
          push_cast
          rw [div_le_iff₀ (by linarith)]; linarith
        refine b.trans ((mul_le_mul hρ3 g ?_ (by norm_num)).trans (by norm_num))
        push_cast
        exact div_nonneg (by linarith) (by linarith)
    have hmd : (m : ℝ) * (1 / d) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hd0 (by norm_num)]; linarith
    have hmd0 : 0 ≤ (m : ℝ) * (1 / d) := by positivity
    have hlast : (m : ℝ) * (1 / d) * (diffEval (rescueBankRho d) (2 + 1) ((1 + C (1 / d) * X) ^ (m - 1)) -
        diffEval (rescueBankRho d) 2 ((1 + C (1 / d) * X) ^ (m - 1))) ≤ 1 / 2 * (338 / 99) := by
      refine (mul_le_mul_of_nonneg_left (show _ ≤ (338 / 99 : ℝ) by linarith) hmd0).trans ?_
      exact mul_le_mul_of_nonneg_right hmd (by norm_num)
    rw [le_div_iff₀ hd0]
    linarith

/-- Estimate (8): `K_j^* - 1 ≤ j ((j-1)/3 + 5/6) / d^3`, for every rescue time. -/
theorem gateBankFactor_bound (d q c : ℝ) (j : ℕ) (hd : 13 ≤ d) (hj : 2 ≤ j)
    (hphys : 2 * (j : ℝ) ≤ d + 1) (hq : 1 - 1 / d ≤ q) (hc : 0 ≤ c) (hcd : c ≤ 1 / d) :
    gateBankFactor d q c j ≤ 1 + j * (((j - 1) / 3 + 5 / 6) / d ^ 3) := by
  have hd0 : 0 < d := by linarith
  have hid : 1 / d ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) hd
  have hi0 : 0 < 1 / d := by positivity
  have hq0 : 0 < q := by linarith
  obtain ⟨hθ0, _⟩ := gateTheta_bounds hq0 hc
  have hθ : gateTheta q c ≤ 1 / d := by
    unfold gateTheta
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨hα0, hα1⟩ := gateAlpha_bounds (1 / d)
  have hαmono : gateAlpha (gateTheta q c) ≤ gateAlpha (1 / d) := by
    unfold gateAlpha
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hα : gateAlpha (1 / d) ≤ 169 / 601 := by
    unfold gateAlpha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρ := rescueBankRho_diffs_nonneg d j hd0 hphys
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  set α := gateAlpha (1 / d)
  have h1 := diffEvalTrunc_mono (m + 2) _ hρ ((gatePoly_mono (gateAlpha_bounds _).1 hαmono hθ0 hθ
    (m + 2)).trans (gatePoly_second hα0 hα1 hi0.le m))
  refine h1.trans ?_
  unfold secondMajorant
  rw [diffEvalTrunc_add, diffEvalTrunc_add, diffEvalTrunc_C_mul, diffEvalTrunc_C_mul]
  have t1 : diffEvalTrunc (m + 2) (rescueBankRho d) 1 = 1 := by
    rw [diffEvalTrunc_eq _ _ _ (by simp), diffEval_one]; simp [rescueBankRho, bankDenominator]
  have t2 : diffEvalTrunc (m + 2) (rescueBankRho d) X = 0 := by
    rw [diffEvalTrunc_eq _ _ _ (by rw [natDegree_X]; omega), ← mul_one X, diffEval_X_mul,
      diffEval_one, diffEval_one]
    simp [rescueBankRho, bankDenominator, hd0.ne']
  have t3 : diffEvalTrunc (m + 2) (rescueBankRho d) (X ^ 2 * (1 + C (1 / d) * X) ^ m) ≤
      1612 / 198 / d := by
    rw [diffEvalTrunc_eq _ _ _ ?_]
    · exact bank_second_tail d m hd hphys
    · refine natDegree_mul_le.trans ?_
      have h1 : (1 + C (1 / d) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      have h2 : ((1 + C (1 / d) * X : ℝ[X]) ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
      rw [natDegree_X_pow]; omega
  rw [t1, t2, mul_zero, add_zero]
  have hA := pairAmount_nonneg hα0 hα1 (show 1 ≤ m + 2 by omega)
  have h3 := mul_le_mul_of_nonneg_left t3 (mul_nonneg hA (sq_nonneg (1 / d)))
  refine add_le_add le_rfl (h3.trans ?_)
  have e : pairAmount α (m + 2) * (1 / d) ^ 2 * (1612 / 198 / d) =
      pairAmount α (m + 2) * (1612 / 198) / d ^ 3 := by field_simp
  rw [e, ← mul_div_assoc ((m + 2 : ℕ) : ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold pairAmount
  have hJ : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set J := ((m + 2 : ℕ) : ℝ)
  have s1 : α ^ 2 ≤ (169 / 601) ^ 2 := pow_le_pow_left₀ hα0 hα 2
  have s2 : α * (1 - α) ≤ 169 / 601 * (432 / 601) := by nlinarith
  have p1 : 0 ≤ J * (J - 1) := by nlinarith
  have m1 := mul_le_mul_of_nonneg_right s1 p1
  have m2 := mul_le_mul_of_nonneg_right s2 (show 0 ≤ J by linarith)
  nlinarith

end PoissonReserve.Paper1
