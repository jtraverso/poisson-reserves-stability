module

public import PoissonReserve.CubicContraction
public import PoissonReserve.ArrayHessianCoefficients

/-!
# The complete finite conditional-curvature-to-profile theorem

The initial Hessian condition is propagated through the explicitly defined
array contractions. The factorial coefficient identity and numerical profile
are proved, including zero activities by a continuous boundary argument.
-/

@[expose] public section


noncomputable section
open scoped BigOperators Topology
namespace PoissonReserve.R019
open R018
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem array_curvature_positive_profile (q : Finset E → ℝ) (b : E → ℝ)
    (D : ℝ) (K : ℕ) (hb : ∀ e, 0 < b e) (hq : PositiveArrayRank q K)
    (hq0 : q ∅ = 1) (hK : K ≤ Fintype.card E) (hD : (K : ℝ) + 2 ≤ D)
    (hcond : ArrayHessianCondition q D K) :
    ∀ j ≤ K, (Nat.factorial j : ℝ) * arrayCoefficient q b j ≤
      (arrayCoefficient q b 1) ^ j * degreeProfile (1 / D) j := by
  by_cases hzero : K = 0
  · subst K
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simp [arrayCoefficient_zero, hq0, degreeProfile_zero]
  · have hD0 : 0 < D := by have h := Nat.cast_nonneg (α := ℝ) K; linarith
    have hKreal : (K : ℝ) ≤ D := by linarith
    have hΛ : 0 < arrayCoefficient q b 1 :=
      arrayCoefficient_positive b q K 1 hb hq hK (by omega)
    apply factorial_contraction_profile (arrayCoefficient q b) D (arrayCoefficient q b 1) K
      hD0 hΛ hKreal (by simpa only [arrayCoefficient_zero] using hq0) rfl
      (fun j hj => arrayCoefficient_positive b q K j hb hq hK hj)
    intro j hj
    have hjK : j ≤ K := by omega
    have hjreal : (j : ℝ) ≤ K := by exact_mod_cast hjK
    have hdegree : 1 < D - (j : ℝ) := by linarith
    have hqiter : 0 < arrayIterate b q j ∅ :=
      (arrayIterate_positive_rank b q K j hb hq hK hjK).1 ∅ (by simp)
    have hH := arrayIterate_hessian_condition b q D K j hb hq hK hD hcond hjK ∅ (by simp)
    have hrec := rawConditionalHessian_coefficient_recurrence b (arrayIterate b q j)
      (D - (j : ℝ)) hdegree hqiter hH
    change arrayIterate b q j ∅ * arrayIterate b q (j + 2) ∅ ≤
      ((D - (j : ℝ) - 1) / (D - (j : ℝ))) * (arrayIterate b q (j + 1) ∅) ^ 2 at hrec
    simpa only [arrayIterate_empty_factorial] using hrec

theorem array_curvature_nonnegative_profile (q : Finset E → ℝ) (b : E → ℝ)
    (D : ℝ) (K : ℕ) (hb : ∀ e, 0 ≤ b e) (hq : PositiveArrayRank q K)
    (hq0 : q ∅ = 1) (hK : K ≤ Fintype.card E) (hD : (K : ℝ) + 2 ≤ D)
    (hcond : ArrayHessianCondition q D K) :
    ∀ j ≤ K, (Nat.factorial j : ℝ) * arrayCoefficient q b j ≤
      (arrayCoefficient q b 1) ^ j * degreeProfile (1 / D) j := by
  intro j hj
  have h := inequality_at_zero_of_positive
    (fun t : ℝ => (Nat.factorial j : ℝ) * arrayCoefficient q (fun e => b e + t) j)
    (fun t : ℝ => (arrayCoefficient q (fun e => b e + t) 1) ^ j * degreeProfile (1 / D) j)
    (continuous_const.mul (arrayCoefficient_continuous_perturbation q b j))
    ((arrayCoefficient_continuous_perturbation q b 1).pow j |>.mul continuous_const)
    (by
      intro t ht
      have hbt : ∀ e, 0 < b e + t := by intro e; linarith [hb e]
      exact array_curvature_positive_profile q (fun e => b e + t) D K
        hbt hq hq0 hK hD hcond j hj)
  simpa only [add_zero] using h

theorem array_curvature_coefficient_bound (q : Finset E → ℝ) (b : E → ℝ)
    (D : ℝ) (K : ℕ) (hb : ∀ e, 0 ≤ b e) (hq : PositiveArrayRank q K)
    (hq0 : q ∅ = 1) (hK : K ≤ Fintype.card E) (hD : (K : ℝ) + 2 ≤ D)
    (hcond : ArrayHessianCondition q D K) :
    ∀ j ≤ K, arrayCoefficient q b j ≤
      ((arrayCoefficient q b 1) ^ j / (Nat.factorial j : ℝ)) * degreeProfile (1 / D) j := by
  intro j hj
  have hf : 0 < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hf).2
  simpa only [mul_comm] using array_curvature_nonnegative_profile q b D K hb hq hq0 hK hD hcond j hj

omit [DecidableEq E] in
theorem positiveArrayRank_full (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) :
    PositiveArrayRank q (Fintype.card E) := by
  constructor
  · exact fun A _ => hq A
  · intro A hA
    have hbound := Finset.card_le_univ A
    omega

theorem array_curvature_profile (q : Finset E → ℝ) (b : E → ℝ) (D : ℝ)
    (hb : ∀ e, 0 ≤ b e) (hq : ∀ A, 0 < q A) (hq0 : q ∅ = 1)
    (hD : (Fintype.card E : ℝ) + 2 ≤ D)
    (hcond : ∀ A, HasNoPositivePlane (rawConditionalHessian q D A)) :
    ∀ j ≤ Fintype.card E, arrayCoefficient q b j ≤
      ((arrayCoefficient q b 1) ^ j / (Nat.factorial j : ℝ)) * degreeProfile (1 / D) j := by
  exact array_curvature_coefficient_bound q b D (Fintype.card E) hb
    (positiveArrayRank_full q hq) hq0 (le_refl _) hD (fun A _ => hcond A)

theorem arrayCoefficient_inclusionMass {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (X : Ω → Finset E) (b : E → ℝ) (j : ℕ) :
    arrayCoefficient (inclusionMass μ X) b j = homogeneousMoment μ X j b := by
  rw [arrayCoefficient_eq_powersetCard, homogeneousMoment_inclusions]
  rfl

theorem arrayCoefficient_generatingPolynomial {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (X : Ω → Finset E) (b : E → ℝ) (j : ℕ) :
    arrayCoefficient (inclusionMass μ X) b j = (generatingPolynomial μ X b).coeff j := by
  rw [arrayCoefficient_inclusionMass, generatingPolynomial_coeff]

end PoissonReserve.R019
