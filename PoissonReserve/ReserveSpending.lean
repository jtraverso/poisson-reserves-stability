module

public import PoissonReserve.BankScalar

/-!
# Spending the explicit degree profile

The product profile C_j is constructed explicitly. Both scalar spending
budgets of G.4 are proved from its factors. A probabilistic birth kernel is
not postulated or certified by this module.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve

open scoped BigOperators

theorem one_add_linear_le_power (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    1 + (n : ℝ) * u ≤ (1 + u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      1 + ((n + 1 : ℕ) : ℝ) * u ≤ (1 + (n : ℝ) * u) * (1 + u) := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg u)]
      _ ≤ (1 + u) ^ n * (1 + u) := mul_le_mul_of_nonneg_right ih (by linarith)

def degreeProfile (gamma : ℝ) (j : ℕ) : ℝ :=
  ∏ ell ∈ Finset.range j, (1 - (ell : ℝ) * gamma)

theorem degreeProfile_zero (gamma : ℝ) : degreeProfile gamma 0 = 1 := by
  simp [degreeProfile]

theorem degreeProfile_one (gamma : ℝ) : degreeProfile gamma 1 = 1 := by
  simp [degreeProfile]

theorem degreeProfile_succ (gamma : ℝ) (j : ℕ) :
    degreeProfile gamma (j + 1) = degreeProfile gamma j * (1 - (j : ℝ) * gamma) := by
  exact Finset.prod_range_succ _ _

theorem degreeProfile_factor_nonneg (gamma : ℝ) (j ell : ℕ)
    (hgamma : 0 ≤ gamma) (hj : (j : ℝ) * gamma ≤ 1) (hell : ell ≤ j) :
    0 ≤ 1 - (ell : ℝ) * gamma := by
  have hcast : (ell : ℝ) ≤ j := by exact_mod_cast hell
  nlinarith [mul_nonneg (sub_nonneg.mpr hcast) hgamma]

theorem degreeProfile_nonneg (gamma : ℝ) (j : ℕ)
    (hgamma : 0 ≤ gamma) (hj : (j : ℝ) * gamma ≤ 1) : 0 ≤ degreeProfile gamma j := by
  exact Finset.prod_nonneg fun ell hell =>
    degreeProfile_factor_nonneg gamma j ell hgamma hj
      (Nat.le_of_lt (Finset.mem_range.mp hell))

theorem degreeProfile_le_one (gamma : ℝ) (j : ℕ)
    (hgamma : 0 ≤ gamma) (hj : (j : ℝ) * gamma ≤ 1) : degreeProfile gamma j ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro ell hell
    exact degreeProfile_factor_nonneg gamma j ell hgamma hj
      (Nat.le_of_lt (Finset.mem_range.mp hell))
  · intro ell _
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ell) hgamma]

theorem degreeProfile_antitone_parameter (gamma gamma' : ℝ) (j : ℕ)
    (hgamma : 0 ≤ gamma) (horder : gamma' ≤ gamma) (hj : (j : ℝ) * gamma ≤ 1) :
    degreeProfile gamma j ≤ degreeProfile gamma' j := by
  apply Finset.prod_le_prod₀
  · intro ell hell
    exact degreeProfile_factor_nonneg gamma j ell hgamma hj
      (Nat.le_of_lt (Finset.mem_range.mp hell))
  · intro ell _
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ell) (sub_nonneg.mpr horder)]

/-- The bracket in G.5, with the degree written as j+1. -/
def birthEnvelope (gamma h : ℝ) (j : ℕ) : ℝ :=
  degreeProfile gamma (j + 1) + ((j : ℝ) + 1) * h * degreeProfile gamma j

theorem birthEnvelope_factor (gamma h : ℝ) (j : ℕ) :
    birthEnvelope gamma h j =
      degreeProfile gamma j * (1 - (j : ℝ) * gamma + ((j : ℝ) + 1) * h) := by
  rw [birthEnvelope, degreeProfile_succ]
  ring

theorem birthEnvelope_nonneg (gamma h : ℝ) (j : ℕ)
    (hgamma : 0 ≤ gamma) (hh : 0 ≤ h) (hj : ((j : ℝ) + 1) * gamma ≤ 1) :
    0 ≤ birthEnvelope gamma h j := by
  unfold birthEnvelope
  have hj0 : (j : ℝ) * gamma ≤ 1 := by nlinarith
  exact add_nonneg (degreeProfile_nonneg gamma (j + 1) hgamma (by simpa using hj))
    (mul_nonneg (mul_nonneg (by positivity) hh) (degreeProfile_nonneg gamma j hgamma hj0))

theorem birthEnvelope_residual_profile (gamma h : ℝ) (j : ℕ)
    (hjpos : 1 ≤ j) (hgamma : 0 ≤ gamma) (hh : 0 ≤ h)
    (hbudget : 2 * h ≤ gamma) (hj : ((j : ℝ) + 1) * gamma ≤ 1) :
    birthEnvelope gamma h j ≤ degreeProfile (gamma - 2 * h) (j + 1) := by
  have hjreal : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
  have hj0 : (j : ℝ) * gamma ≤ 1 := by nlinarith
  have hp0 := degreeProfile_nonneg gamma j hgamma hj0
  have hmono := degreeProfile_antitone_parameter gamma (gamma - 2 * h) j
    hgamma (by linarith) hj0
  have hnewbound : (j : ℝ) * (gamma - 2 * h) ≤ 1 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh]
  have hright := degreeProfile_factor_nonneg (gamma - 2 * h) j j
    (sub_nonneg.mpr hbudget) hnewbound (le_refl j)
  have hbracket :
      1 - (j : ℝ) * gamma + ((j : ℝ) + 1) * h ≤
        1 - (j : ℝ) * (gamma - 2 * h) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hjreal) hh]
  rw [birthEnvelope_factor, degreeProfile_succ]
  exact (mul_le_mul_of_nonneg_left hbracket hp0).trans
    (mul_le_mul_of_nonneg_right hmono hright)

theorem birthEnvelope_poisson_budget (gamma h sigma : ℝ) (j : ℕ)
    (hjpos : 1 ≤ j) (hgamma : 0 ≤ gamma) (hh : 0 ≤ h)
    (hsigma : 0 ≤ sigma) (hsigma1 : sigma ≤ 1)
    (hbudget : 2 * (1 - sigma) * h ≤ gamma)
    (hj : ((j : ℝ) + 1) * gamma ≤ 1) :
    birthEnvelope gamma h j ≤ (1 + sigma * h) ^ (j + 1) := by
  have hjreal : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
  have hj0 : (j : ℝ) * gamma ≤ 1 := by nlinarith
  have hp0 := degreeProfile_nonneg gamma j hgamma hj0
  have hp1 := degreeProfile_le_one gamma j hgamma hj0
  have hsh : 0 ≤ sigma * h := mul_nonneg hsigma hh
  have hgap : 0 ≤ (1 - sigma) * h := mul_nonneg (sub_nonneg.mpr hsigma1) hh
  have hbracket :
      1 - (j : ℝ) * gamma + ((j : ℝ) + 1) * h ≤
        1 + ((j : ℝ) + 1) * (sigma * h) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hbudget),
      mul_nonneg (sub_nonneg.mpr hjreal) hgap]
  rw [birthEnvelope_factor]
  calc
    _ ≤ degreeProfile gamma j * (1 + ((j : ℝ) + 1) * (sigma * h)) :=
      mul_le_mul_of_nonneg_left hbracket hp0
    _ ≤ 1 + ((j : ℝ) + 1) * (sigma * h) :=
      mul_le_of_le_one_left (by positivity) hp1
    _ ≤ (1 + sigma * h) ^ (j + 1) := by
      simpa using one_add_linear_le_power (sigma * h) hsh (j + 1)

theorem birthEnvelope_half_profile (gamma : ℝ) (j : ℕ)
    (hjpos : 1 ≤ j) (hgamma : 0 ≤ gamma) (hj : ((j : ℝ) + 1) * gamma ≤ 1) :
    birthEnvelope gamma (gamma / 4) j ≤ degreeProfile (gamma / 2) (j + 1) := by
  have h := birthEnvelope_residual_profile gamma (gamma / 4) j hjpos hgamma
    (by positivity) (by linarith) hj
  convert h using 1
  congr 1
  ring

theorem residual_profile_with_intensity (gamma h sigma lambda : ℝ) (j : ℕ)
    (hjpos : 1 ≤ j) (hgamma : 0 ≤ gamma) (hh : 0 ≤ h)
    (hbudget : 2 * h ≤ gamma) (hj : ((j : ℝ) + 1) * gamma ≤ 1)
    (hsigma : 0 ≤ sigma) (hlambda : 0 ≤ lambda) :
    birthEnvelope gamma h j * lambda ^ (j + 1) ≤
      degreeProfile (gamma - 2 * h) (j + 1) *
        ((1 + sigma * h) * lambda) ^ (j + 1) := by
  have hres := birthEnvelope_residual_profile gamma h j hjpos hgamma hh hbudget hj
  have hnew := degreeProfile_nonneg (gamma - 2 * h) (j + 1)
    (by linarith) (by push_cast; nlinarith [mul_nonneg (by positivity : 0 ≤ (j : ℝ) + 1) hh])
  have hl : lambda ≤ (1 + sigma * h) * lambda := by
    nlinarith [mul_nonneg (mul_nonneg hsigma hh) hlambda]
  exact (mul_le_mul_of_nonneg_right hres (pow_nonneg hlambda _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlambda hl _) hnew)

end PoissonReserve
