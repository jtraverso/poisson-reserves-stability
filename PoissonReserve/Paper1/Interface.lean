module

public import PoissonReserve.FiniteLaw
public import PoissonReserve.ReserveSpending
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp

/-!
# The factorial reserve interface, overload and weighted loads (P7, P10, P12)

Everything here is parametric in the reserve `γ`. No value of `γ` is asserted for
the marked laws in this file.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1

variable {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω]

/-- The intensity computed from the exact marginals of the law. -/
def lawIntensity (μ : Ω → ℝ) (M : Ω → Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ e, marginalMass μ M e * w e

/-- `j! J_j(w) ≤ Λ(w)^j C_j(γ)` for all nonnegative weights and `j ≤ r`,
with zero coefficients above `r`. -/
structure FactorialReserve (μ : Ω → ℝ) (M : Ω → Finset ι) (γ : ℝ) (r : ℕ) : Prop where
  prob : probabilityWeights μ
  profile : ∀ w : ι → ℝ, (∀ e, 0 ≤ w e) → ∀ j ≤ r,
    (generatingPolynomial μ M w).coeff j ≤
      lawIntensity μ M w ^ j / (j.factorial : ℝ) * degreeProfile γ j
  vanish : ∀ w : ι → ℝ, ∀ j, r < j → (generatingPolynomial μ M w).coeff j = 0

omit [Fintype ι] in
theorem marginalMass_nonneg (μ : Ω → ℝ) (M : Ω → Finset ι) (hμ : ∀ ω, 0 ≤ μ ω) (e : ι) :
    0 ≤ marginalMass μ M e := inclusionMass_nonneg μ M hμ {e}

theorem lawIntensity_nonneg (μ : Ω → ℝ) (M : Ω → Finset ι) (hμ : ∀ ω, 0 ≤ μ ω)
    (w : ι → ℝ) (hw : ∀ e, 0 ≤ w e) : 0 ≤ lawIntensity μ M w :=
  Finset.sum_nonneg fun e _ => mul_nonneg (marginalMass_nonneg μ M hμ e) (hw e)

/-- P7: a larger reserve implies every smaller nonnegative one through the rank. -/
theorem FactorialReserve.mono {μ : Ω → ℝ} {M : Ω → Finset ι} {γ γ' : ℝ} {r : ℕ}
    (h : FactorialReserve μ M γ r) (hle : γ' ≤ γ) (hγ : 0 ≤ γ) (hr : (r : ℝ) * γ ≤ 1) :
    FactorialReserve μ M γ' r := by
  refine ⟨h.prob, fun w hw j hj => (h.profile w hw j hj).trans ?_, h.vanish⟩
  have hjr : (j : ℝ) ≤ r := by exact_mod_cast hj
  exact mul_le_mul_of_nonneg_left
    (degreeProfile_antitone_parameter γ γ' j hγ hle
      ((mul_le_mul_of_nonneg_right hjr hγ).trans hr))
    (div_nonneg (pow_nonneg (lawIntensity_nonneg μ M h.prob.1 w hw) j) (Nat.cast_nonneg _))

/-- Indicator activity of a fixed resource. -/
def indicator (F : Finset ι) (e : ι) : ℝ := if e ∈ F then 1 else 0

omit [Fintype ι] [Fintype Ω] in
theorem sum_monomial_indicator (S F : Finset ι) (j : ℕ) :
    ∑ t ∈ S.powersetCard j, monomial t (indicator F) = ((S ∩ F).card.choose j : ℝ) := by
  have h1 : ∀ t : Finset ι, monomial t (indicator F) = if t ⊆ F then 1 else 0 := by
    intro t
    by_cases ht : t ⊆ F
    · rw [ite_eq_left ht]
      exact Finset.prod_eq_one fun i hi => by simp [indicator, ht hi]
    · rw [ite_eq_right ht]
      obtain ⟨i, hi, hiF⟩ := Finset.not_subset.mp ht
      exact Finset.prod_eq_zero hi (by simp [indicator, hiF])
  simp_rw [h1]
  rw [Finset.sum_boole, ← Finset.card_powersetCard]
  congr 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
  tauto

omit [Fintype ι] in
/-- The factorial moments of the load of a fixed resource. -/
theorem coeff_indicator (μ : Ω → ℝ) (M : Ω → Finset ι) (F : Finset ι) (j : ℕ) :
    (generatingPolynomial μ M (indicator F)).coeff j =
      ∑ ω, μ ω * ((M ω ∩ F).card.choose j : ℝ) := by
  rw [generatingPolynomial_coeff]
  exact Finset.sum_congr rfl fun ω _ => by rw [sum_monomial_indicator]

/-- Probability of an event of the finite law. -/
def eventMass (μ : Ω → ℝ) (A : Ω → Prop) [DecidablePred A] : ℝ :=
  ∑ ω, if A ω then μ ω else 0

theorem lawIntensity_indicator (μ : Ω → ℝ) (M : Ω → Finset ι) (F : Finset ι) :
    lawIntensity μ M (indicator F) = ∑ e ∈ F, marginalMass μ M e := by
  simp [lawIntensity, indicator, Finset.sum_ite_mem]

/-- P10: the overload bound for a resource fixed before sampling. -/
theorem FactorialReserve.overload {μ : Ω → ℝ} {M : Ω → Finset ι} {γ : ℝ} {r : ℕ}
    (h : FactorialReserve μ M γ r) (F : Finset ι) (k j : ℕ) (hjk : j ≤ k) (hjr : j ≤ r) :
    eventMass μ (fun ω => k ≤ (M ω ∩ F).card) ≤
      (∑ e ∈ F, marginalMass μ M e) ^ j * degreeProfile γ j / (k.descFactorial j : ℝ) := by
  have hc : (0 : ℝ) < k.choose j := by exact_mod_cast Nat.choose_pos hjk
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hmarkov : (k.choose j : ℝ) * eventMass μ (fun ω => k ≤ (M ω ∩ F).card) ≤
      (generatingPolynomial μ M (indicator F)).coeff j := by
    rw [coeff_indicator, eventMass, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose j hω) (h.prob.1 ω)
    · rw [mul_zero]
      exact mul_nonneg (h.prob.1 ω) (Nat.cast_nonneg _)
  have hp := h.profile (indicator F) (fun e => by unfold indicator; split_ifs <;> norm_num) j hjr
  rw [lawIntensity_indicator] at hp
  have hd : (k.descFactorial j : ℝ) = j.factorial * k.choose j := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k j
  rw [hd, le_div_iff₀ (mul_pos hf hc)]
  have h2 := mul_le_mul_of_nonneg_left (hmarkov.trans hp) hf.le
  calc _ = (j.factorial : ℝ) * ((k.choose j : ℝ) * eventMass μ (fun ω => k ≤ (M ω ∩ F).card)) := by
        ring
    _ ≤ _ := h2
    _ = _ := by field_simp

/-- Above the rank the overload event has probability zero. -/
theorem FactorialReserve.overload_above_rank {μ : Ω → ℝ} {M : Ω → Finset ι} {γ : ℝ} {r : ℕ}
    (h : FactorialReserve μ M γ r) (F : Finset ι) (k : ℕ) (hk : r < k) :
    eventMass μ (fun ω => k ≤ (M ω ∩ F).card) = 0 := by
  have hz := h.vanish (indicator F) k hk
  rw [coeff_indicator] at hz
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
    mul_nonneg (h.prob.1 ω) (Nat.cast_nonneg _)).mp hz
  refine Finset.sum_eq_zero fun ω hω => ?_
  split_ifs with hkω
  · have hpos : ((M ω ∩ F).card.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hkω).ne'
    exact (mul_eq_zero.mp (hterm ω hω)).resolve_right hpos
  · rfl

/-- Union bound over finitely many fixed resources; no independence is used. -/
theorem eventMass_exists_le {κ : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (T : Finset κ)
    (A : κ → Ω → Prop) [∀ a, DecidablePred (A a)] [DecidablePred fun ω => ∃ a ∈ T, A a ω] :
    eventMass μ (fun ω => ∃ a ∈ T, A a ω) ≤ ∑ a ∈ T, eventMass μ (A a) := by
  unfold eventMass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hnn : ∀ a ∈ T, 0 ≤ if A a ω then μ ω else 0 := fun a _ => by
    split_ifs
    · exact hμ ω
    · exact le_rfl
  split_ifs with hex
  · obtain ⟨a, ha, haω⟩ := hex
    calc μ ω = if A a ω then μ ω else 0 := by rw [ite_eq_left haω]
      _ ≤ _ := Finset.single_le_sum hnn ha
  · exact Finset.sum_nonneg hnn

/-- Exponential activities attached to the costs `c`. -/
def expActivity (c : ι → ℝ) (t : ℝ) (e : ι) : ℝ := Real.exp (t * c e) - 1

/-- P12: the weighted load bound, keeping every factor `C_j(γ)`. -/
theorem FactorialReserve.weighted_load {μ : Ω → ℝ} {M : Ω → Finset ι} {γ : ℝ} {r : ℕ}
    (h : FactorialReserve μ M γ r) (c : ι → ℝ) (hc : ∀ e, 0 ≤ c e) (t : ℝ) (ht : 0 ≤ t)
    (b : ℝ) [DecidablePred fun ω => b ≤ ∑ e ∈ M ω, c e] :
    eventMass μ (fun ω => b ≤ ∑ e ∈ M ω, c e) ≤
      Real.exp (-(t * b)) * ∑ j ∈ Finset.range (r + 1),
        lawIntensity μ M (expActivity c t) ^ j / (j.factorial : ℝ) * degreeProfile γ j := by
  have hw : ∀ e, 0 ≤ expActivity c t e := fun e =>
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hc e)))
  have heval : (generatingPolynomial μ M (expActivity c t)).eval 1 =
      ∑ ω, μ ω * Real.exp (t * ∑ e ∈ M ω, c e) := by
    simp [generatingPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_prod, expActivity,
      Finset.mul_sum, Real.exp_sum]
  have hdeg : (generatingPolynomial μ M (expActivity c t)).natDegree < r + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
      ((Polynomial.degree_le_iff_coeff_zero _ _).mpr fun N hN =>
        h.vanish _ N (by exact_mod_cast hN)))
  have hsum : ∑ ω, μ ω * Real.exp (t * ∑ e ∈ M ω, c e) ≤
      ∑ j ∈ Finset.range (r + 1),
        lawIntensity μ M (expActivity c t) ^ j / (j.factorial : ℝ) * degreeProfile γ j := by
    rw [← heval, Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_le_sum fun j hj => ?_
    simpa using h.profile _ hw j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)
  rw [eventMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with hω
  · have hone : 1 ≤ Real.exp (-(t * b)) * Real.exp (t * ∑ e ∈ M ω, c e) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hω ht])
    nlinarith [mul_le_mul_of_nonneg_left hone (h.prob.1 ω)]
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (h.prob.1 ω) (Real.exp_pos _).le)

end PoissonReserve.Paper1
