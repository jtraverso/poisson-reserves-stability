module

public import PoissonReserve.Paper1.BridgeAssembly27
public import PoissonReserve.Paper1.TwoSevenRepairHyp

/-!
# The rows `(s, d) = (2, 7)`: `Rescue27` and `Redirection27` at `g = 1147/12500`

Both marked laws are bounded on every compatible support through their exact gate averages
(`TwoSevenRescueHyp`, `TwoSevenRepairHyp`); `ts_profile` turns the bounds by support type into
the factorial profile with `γ = g/2`. Degrees `0, 1` are exact and degrees above `4 = 2·|B|`
vanish.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

theorem rescue27.{u} : Rescue27.{u} (1147 / 12500) := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb hV hB t ht ht1
  have hγ : (1147 / 12500 : ℝ) / (Fintype.card B : ℝ) = γ27 := by
    rw [hB]; norm_num [γ27]
  have hr : 2 * Fintype.card B = 4 := by rw [hB]
  rw [hγ, hr]
  have hp : ∀ e, marginalMass (markedPathWeight net emb 7 t) (markedPathOutput net emb) e =
      349 / 1680 + t / 252 := by
    intro e
    have h := markedPath_marginal_nat net emb 7 hV (by norm_num) t e
    simp only [Nat.cast_ofNat] at h
    rw [h, rs27_p]
  have hprob := markedPathWeight_probability net emb 7 t (by norm_num) ht ht1
  refine ⟨hprob, ?_, ?_⟩
  · intro w hw j hj
    have hI : lawIntensity (markedPathWeight net emb 7 t) (markedPathOutput net emb) w =
        (349 / 1680 + t / 252) * ∑ e, w e := by
      simp only [lawIntensity, hp, Finset.mul_sum]
    rw [hI]
    by_cases hj0 : j = 0
    · subst j
      rw [generatingPolynomial_coeff_zero _ _ hprob]
      simp [degreeProfile_zero]
    by_cases hj1 : j = 1
    · subst j
      rw [generatingPolynomial_coeff_one]
      simp_rw [hp]
      simp [degreeProfile_one, Finset.mul_sum]
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have h := ts_profile hB (markedPathWeight net emb 7 t) (markedPathOutput net emb)
      (markedPath_lawCompatible net emb 7 t) (rescue27_hyp net emb hV t ht ht1 hB) w hw j
      (by omega) hj
    rw [div_mul_eq_mul_div, le_div_iff₀ hf]
    linarith
  · intro w j hj
    exact markedPath_coefficient_above_rank net emb 7 t w j
      (lt_of_le_of_lt (min_le_left _ _) (by rw [hr]; exact hj))

theorem redirection27.{u} : Redirection27.{u} (1147 / 12500) := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb hV hB h h0 h1
  have hγ : (1147 / 12500 : ℝ) / (Fintype.card B : ℝ) = γ27 := by
    rw [hB]; norm_num [γ27]
  have hr : 2 * Fintype.card B = 4 := by rw [hB]
  rw [hγ, hr]
  have hcast : (Fintype.card V : ℝ) - 1 = 7 := by rw [hV]; norm_num
  have hp : ∀ e, marginalMass (markedRedirectionWeight net emb h)
      (markedRedirectionPathOutput net emb) e = 9 / 56 + 79 * h / 1680 := by
    intro e
    rw [markedRedirection_marginal_exact net emb h e, hcast, rd27_p]
  have hprob := markedRedirectionWeight_probability net emb h h0 h1
  refine ⟨hprob, ?_, ?_⟩
  · intro w hw j hj
    have hI : lawIntensity (markedRedirectionWeight net emb h)
        (markedRedirectionPathOutput net emb) w = (9 / 56 + 79 * h / 1680) * ∑ e, w e := by
      simp only [lawIntensity, hp, Finset.mul_sum]
    rw [hI]
    by_cases hj0 : j = 0
    · subst j
      rw [generatingPolynomial_coeff_zero _ _ hprob]
      simp [degreeProfile_zero]
    by_cases hj1 : j = 1
    · subst j
      rw [generatingPolynomial_coeff_one]
      simp_rw [hp]
      simp [degreeProfile_one, Finset.mul_sum]
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hh := ts_profile hB (markedRedirectionWeight net emb h)
      (markedRedirectionPathOutput net emb) (markedRedirection_lawCompatible net emb h)
      (repair27_hyp net emb hV h h0 h1 hB) w hw j (by omega) hj
    rw [div_mul_eq_mul_div, le_div_iff₀ hf]
    linarith
  · intro w j hj
    exact markedRedirection_coefficient_above_rank net emb 7 j hV
      (lt_of_le_of_lt (min_le_left _ _) (by rw [hr]; exact hj)) h w

end PoissonReserve.Paper1
