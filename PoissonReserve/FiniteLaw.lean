module

public import PoissonReserve.Polynomial
public import Poisson.Spec
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Finite laws and the exact homogeneous-moment bridge

The inclusion coefficients are calculated from an actual finite weighted
sample space. The generating-polynomial coefficient identity is proved here,
then connected to the compatible-support compression theorem.
-/

@[expose] public section


noncomputable section

/- The same real numerals occur in different modules of the solution and in
one file in the challenge. Name their standard witnesses so that Lean does
not assign them different auxiliary names depending on declaration order. -/
namespace PoissonReserve.WeightNumerals

scoped instance two : Nat.AtLeastTwo 2 := inferInstance
scoped instance three : Nat.AtLeastTwo 3 := inferInstance
scoped instance four : Nat.AtLeastTwo 4 := inferInstance
scoped instance six : Nat.AtLeastTwo 6 := inferInstance

end PoissonReserve.WeightNumerals

namespace PoissonReserve

open scoped BigOperators

variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

def probabilityWeights (μ : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1

-- The inclusion mass is the one of the registered entry poisson-matchings
-- (PALOMAR-2026-12-11-000022, `PoissonMatching.inclusionMass`): reused, not redefined.
export PoissonMatching (inclusionMass)

def marginalMass (μ : Ω → ℝ) (M : Ω → Finset ι) (i : ι) : ℝ :=
  inclusionMass μ M {i}

def homogeneousMoment (μ : Ω → ℝ) (M : Ω → Finset ι) (j : ℕ)
    (b : ι → ℝ) : ℝ :=
  ∑ ω, μ ω * ∑ s ∈ (M ω).powersetCard j, monomial s b

def generatingPolynomial (μ : Ω → ℝ) (M : Ω → Finset ι)
    (b : ι → ℝ) : Polynomial ℝ :=
  ∑ ω, Polynomial.C (μ ω) *
    ∏ i ∈ M ω, (1 + Polynomial.C (b i) * Polynomial.X)

def lawCompatible (R : ι → ι → Prop) (μ : Ω → ℝ) (M : Ω → Finset ι) : Prop :=
  ∀ ω, μ ω ≠ 0 → compatibleSet R (M ω)

omit [DecidableEq ι] in
theorem compatibleSet_subset {R : ι → ι → Prop} {s t : Finset ι}
    (ht : compatibleSet R t) (hst : s ⊆ t) : compatibleSet R s := by
  intro i hi j hj hij
  exact ht i (hst hi) j (hst hj) hij

theorem inclusionMass_nonneg (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : ∀ ω, 0 ≤ μ ω) (s : Finset ι) : 0 ≤ inclusionMass μ M s := by
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact hμ ω
  · exact le_rfl

theorem inclusionMass_empty (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : probabilityWeights μ) : inclusionMass μ M ∅ = 1 := by
  simpa [inclusionMass] using hμ.2

theorem inclusionMass_antitone (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : ∀ ω, 0 ≤ μ ω) {s t : Finset ι} (hst : s ⊆ t) :
    inclusionMass μ M t ≤ inclusionMass μ M s := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases ht : t ⊆ M ω
  · simp [ht, hst.trans ht]
  · simp only [ite_eq_right ht]
    split_ifs
    · exact hμ ω
    · exact le_rfl

theorem inclusionMass_le_marginal (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : ∀ ω, 0 ≤ μ ω) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    inclusionMass μ M s ≤ marginalMass μ M i := by
  exact inclusionMass_antitone μ M hμ (Finset.singleton_subset_iff.mpr hi)

theorem inclusionMass_zero_of_marginal_zero (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : ∀ ω, 0 ≤ μ ω) {s : Finset ι} {i : ι} (hi : i ∈ s)
    (hp : marginalMass μ M i = 0) : inclusionMass μ M s = 0 := by
  apply le_antisymm
  · simpa only [hp] using inclusionMass_le_marginal μ M hμ hi
  · exact inclusionMass_nonneg μ M hμ s

theorem inclusionMass_zero_of_incompatible {R : ι → ι → Prop}
    (μ : Ω → ℝ) (M : Ω → Finset ι) (hM : lawCompatible R μ M)
    (s : Finset ι) (hs : ¬ compatibleSet R s) : inclusionMass μ M s = 0 := by
  apply Finset.sum_eq_zero
  intro ω _
  by_cases hsub : s ⊆ M ω
  · simp only [ite_eq_left hsub]
    by_contra hμ
    exact hs (compatibleSet_subset (hM ω hμ) hsub)
  · simp [hsub]

omit [DecidableEq ι] in
theorem polynomial_monomial_product (s : Finset ι) (b : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.C (b i) * Polynomial.X : Polynomial ℝ)) =
      Polynomial.C (monomial s b) * Polynomial.X ^ s.card := by
  rw [Finset.prod_mul_distrib]
  simp [monomial, ← map_prod]

omit [DecidableEq ι] in
theorem generatingProduct_coeff (s : Finset ι) (b : ι → ℝ) (j : ℕ) :
    (∏ i ∈ s, (1 + Polynomial.C (b i) * Polynomial.X : Polynomial ℝ)).coeff j =
      ∑ t ∈ s.powersetCard j, monomial t b := by
  rw [Finset.prod_one_add]
  simp_rw [polynomial_monomial_product]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  simp only [eq_comm]

omit [DecidableEq ι] in
theorem generatingPolynomial_coeff (μ : Ω → ℝ) (M : Ω → Finset ι)
    (b : ι → ℝ) (j : ℕ) :
    (generatingPolynomial μ M b).coeff j = homogeneousMoment μ M j b := by
  simp only [generatingPolynomial, homogeneousMoment, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, generatingProduct_coeff]

omit [DecidableEq ι] in
theorem homogeneousMoment_zero (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : probabilityWeights μ) (b : ι → ℝ) : homogeneousMoment μ M 0 b = 1 := by
  simpa [homogeneousMoment, Finset.powersetCard_zero, monomial] using hμ.2

variable [Fintype ι]

theorem powersetCard_filter_univ (s : Finset ι) (j : ℕ) :
    s.powersetCard j = ((Finset.univ : Finset ι).powersetCard j).filter (· ⊆ s) := by
  ext t
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
  exact and_comm

theorem homogeneousMoment_inclusions (μ : Ω → ℝ) (M : Ω → Finset ι)
    (b : ι → ℝ) (j : ℕ) :
    homogeneousMoment μ M j b =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard j,
        inclusionMass μ M s * monomial s b := by
  classical
  unfold homogeneousMoment
  calc
    _ = ∑ ω, ∑ s ∈ (Finset.univ : Finset ι).powersetCard j,
        (if s ⊆ M ω then μ ω else 0) * monomial s b := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [powersetCard_filter_univ (M ω) j, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [inclusionMass, Finset.sum_mul]

def compatibleDegreeFamily (R : ι → ι → Prop) (j : ℕ) : Finset (Finset ι) := by
  classical
  exact ((Finset.univ : Finset ι).powersetCard j).filter (compatibleSet R)

omit [DecidableEq ι] in
theorem compatibleDegreeFamily_compatible (R : ι → ι → Prop) (j : ℕ) :
    ∀ s ∈ compatibleDegreeFamily R j, compatibleSet R s := by
  classical
  intro s hs
  exact (Finset.mem_filter.mp hs).2

theorem homogeneousMoment_cliquePolynomial {R : ι → ι → Prop}
    (μ : Ω → ℝ) (M : Ω → Finset ι) (hM : lawCompatible R μ M)
    (j : ℕ) (b : ι → ℝ) :
    homogeneousMoment μ M j b =
      cliquePolynomial (compatibleDegreeFamily R j) (inclusionMass μ M) b := by
  classical
  rw [homogeneousMoment_inclusions]
  simp only [cliquePolynomial, compatibleDegreeFamily, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : compatibleSet R s
  · simp [hs]
  · simp [hs, inclusionMass_zero_of_incompatible μ M hM s hs]

omit [Fintype ι] in
theorem marginalMass_nonneg (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : ∀ ω, 0 ≤ μ ω) (i : ι) : 0 ≤ marginalMass μ M i :=
  inclusionMass_nonneg μ M hμ {i}

omit [Fintype ι] in
theorem marginalMass_le_one (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : probabilityWeights μ) (i : ι) : marginalMass μ M i ≤ 1 := by
  have h := inclusionMass_antitone μ M hμ.1 (Finset.empty_subset {i})
  simpa only [inclusionMass_empty μ M hμ, marginalMass] using h

omit [DecidableEq ι] [Fintype ι] in
theorem homogeneousMoment_nonneg (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : ∀ ω, 0 ≤ μ ω) (j : ℕ) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ homogeneousMoment μ M j b := by
  apply Finset.sum_nonneg
  intro ω _
  apply mul_nonneg (hμ ω)
  apply Finset.sum_nonneg
  intro s _
  exact Finset.prod_nonneg (fun i _ => hb i)

theorem homogeneousMoment_one (μ : Ω → ℝ) (M : Ω → Finset ι)
    (b : ι → ℝ) :
    homogeneousMoment μ M 1 b = ∑ i, marginalMass μ M i * b i := by
  rw [homogeneousMoment_inclusions, Finset.powersetCard_one]
  simp [monomial, marginalMass]

omit [DecidableEq ι] [Fintype ι] in
theorem homogeneousMoment_above_rank (μ : Ω → ℝ) (M : Ω → Finset ι)
    (r j : ℕ) (hM : ∀ ω, μ ω ≠ 0 → (M ω).card ≤ r) (hj : r < j)
    (b : ι → ℝ) : homogeneousMoment μ M j b = 0 := by
  apply Finset.sum_eq_zero
  intro ω _
  by_cases hμ : μ ω = 0
  · simp [hμ]
  · have hc : (M ω).card < j := lt_of_le_of_lt (hM ω hμ) hj
    rw [Finset.powersetCard_eq_empty.mpr hc]
    simp

def normalizedMoment (μ : Ω → ℝ) (M : Ω → Finset ι) (j : ℕ)
    (x : ι → ℝ) : ℝ :=
  homogeneousMoment μ M j (fun i => x i / marginalMass μ M i)

omit [DecidableEq ι] [Fintype ι] in
theorem monomial_div (s : Finset ι) (x p : ι → ℝ) :
    monomial s (fun i => x i / p i) = monomial s x / monomial s p := by
  unfold monomial
  rw [Finset.prod_div_distrib]

theorem normalizedMoment_cliquePolynomial {R : ι → ι → Prop}
    (μ : Ω → ℝ) (M : Ω → Finset ι) (hM : lawCompatible R μ M)
    (j : ℕ) (x : ι → ℝ) :
    normalizedMoment μ M j x =
      cliquePolynomial (compatibleDegreeFamily R j)
        (fun s => inclusionMass μ M s / monomial s (marginalMass μ M)) x := by
  rw [normalizedMoment, homogeneousMoment_cliquePolynomial μ M hM]
  unfold cliquePolynomial
  apply Finset.sum_congr rfl
  intro s _
  rw [monomial_div]
  ring

theorem normalizedMoment_weighted (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : ∀ ω, 0 ≤ μ ω) (j : ℕ) (b : ι → ℝ) :
    normalizedMoment μ M j (fun i => marginalMass μ M i * b i) =
      homogeneousMoment μ M j b := by
  classical
  unfold normalizedMoment
  rw [homogeneousMoment_inclusions, homogeneousMoment_inclusions]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hp : ∀ i ∈ s, marginalMass μ M i ≠ 0
  · congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact mul_div_cancel_left₀ (b i) (hp i hi)
  · push Not at hp
    obtain ⟨i, hi, hp⟩ := hp
    rw [inclusionMass_zero_of_marginal_zero μ M hμ hi hp]
    simp

theorem affineConflict_normalizedMoment {R : ι → ι → Prop}
    (μ : Ω → ℝ) (M : Ω → Finset ι) (hM : lawCompatible R μ M) (j : ℕ) :
    AffineConflict (normalizedMoment μ M j) R := by
  have heq := funext (normalizedMoment_cliquePolynomial μ M hM j)
  rw [heq]
  exact affineConflict_cliquePolynomial _ _ (compatibleDegreeFamily_compatible R j)

theorem normalizedMoment_compression {R : ι → ι → Prop}
    (μ : Ω → ℝ) (M : Ω → Finset ι) (hM : lawCompatible R μ M)
    (j : ℕ) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ intensity y = intensity x ∧
      normalizedMoment μ M j x ≤ normalizedMoment μ M j y ∧ compatibleSupport R y := by
  exact exists_compatible_compression (affineConflict_normalizedMoment μ M hM j) x hx

theorem homogeneousMoment_bound_from_compatible {R : ι → ι → Prop}
    (μ : Ω → ℝ) (M : Ω → Finset ι) (hμ : ∀ ω, 0 ≤ μ ω)
    (hM : lawCompatible R μ M) (j : ℕ) (B : ℝ → ℝ)
    (hB : ∀ y, (∀ i, 0 ≤ y i) → compatibleSupport R y →
      normalizedMoment μ M j y ≤ B (intensity y))
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    homogeneousMoment μ M j b ≤ B (∑ i, marginalMass μ M i * b i) := by
  have hx : ∀ i, 0 ≤ marginalMass μ M i * b i := fun i =>
    mul_nonneg (marginalMass_nonneg μ M hμ i) (hb i)
  have h := bound_from_compatible_support (affineConflict_normalizedMoment μ M hM j)
    B hB (fun i => marginalMass μ M i * b i) hx
  simpa only [normalizedMoment_weighted μ M hμ, intensity] using h

theorem generatingPolynomial_coeff_bound {R : ι → ι → Prop}
    (μ : Ω → ℝ) (M : Ω → Finset ι) (hμ : ∀ ω, 0 ≤ μ ω)
    (hM : lawCompatible R μ M) (j : ℕ) (B : ℝ → ℝ)
    (hB : ∀ y, (∀ i, 0 ≤ y i) → compatibleSupport R y →
      normalizedMoment μ M j y ≤ B (intensity y))
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (generatingPolynomial μ M b).coeff j ≤
      B (∑ i, marginalMass μ M i * b i) := by
  rw [generatingPolynomial_coeff]
  exact homogeneousMoment_bound_from_compatible μ M hμ hM j B hB b hb

omit [DecidableEq ι] [Fintype ι] in
theorem generatingPolynomial_coeff_zero (μ : Ω → ℝ) (M : Ω → Finset ι)
    (hμ : probabilityWeights μ) (b : ι → ℝ) :
    (generatingPolynomial μ M b).coeff 0 = 1 := by
  rw [generatingPolynomial_coeff, homogeneousMoment_zero μ M hμ]

theorem generatingPolynomial_coeff_one (μ : Ω → ℝ) (M : Ω → Finset ι)
    (b : ι → ℝ) :
    (generatingPolynomial μ M b).coeff 1 = ∑ i, marginalMass μ M i * b i := by
  rw [generatingPolynomial_coeff, homogeneousMoment_one]

theorem homogeneousMoment_mono_inclusions {Ω' : Type*} [Fintype Ω']
    (μ : Ω → ℝ) (M : Ω → Finset ι) (ν : Ω' → ℝ) (N : Ω' → Finset ι)
    (j : ℕ) (h : ∀ s : Finset ι, s.card = j → inclusionMass μ M s ≤ inclusionMass ν N s)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    homogeneousMoment μ M j b ≤ homogeneousMoment ν N j b := by
  rw [homogeneousMoment_inclusions, homogeneousMoment_inclusions]
  apply Finset.sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_right (h s (Finset.mem_powersetCard.mp hs).2)
  exact Finset.prod_nonneg (fun i _ => hb i)

theorem generatingPolynomial_coeff_mono_inclusions {Ω' : Type*} [Fintype Ω']
    (μ : Ω → ℝ) (M : Ω → Finset ι) (ν : Ω' → ℝ) (N : Ω' → Finset ι)
    (j : ℕ) (h : ∀ s : Finset ι, s.card = j → inclusionMass μ M s ≤ inclusionMass ν N s)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (generatingPolynomial μ M b).coeff j ≤ (generatingPolynomial ν N b).coeff j := by
  rw [generatingPolynomial_coeff, generatingPolynomial_coeff]
  exact homogeneousMoment_mono_inclusions μ M ν N j h b hb

variable {C : Type*} [Fintype C]

def mixtureWeights (θ : C → ℝ) (μ : C → Ω → ℝ) (z : C × Ω) : ℝ :=
  θ z.1 * μ z.1 z.2

def mixtureSet (M : C → Ω → Finset ι) (z : C × Ω) : Finset ι := M z.1 z.2

theorem probabilityWeights_mixture (θ : C → ℝ) (μ : C → Ω → ℝ)
    (hθ : probabilityWeights θ) (hμ : ∀ c, probabilityWeights (μ c)) :
    probabilityWeights (mixtureWeights θ μ) := by
  constructor
  · intro z
    exact mul_nonneg (hθ.1 z.1) ((hμ z.1).1 z.2)
  · unfold mixtureWeights
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hμ _).2, mul_one]
    exact hθ.2

omit [Fintype ι] in
theorem inclusionMass_mixture (θ : C → ℝ) (μ : C → Ω → ℝ)
    (M : C → Ω → Finset ι) (s : Finset ι) :
    inclusionMass (mixtureWeights θ μ) (mixtureSet M) s =
      ∑ c, θ c * inclusionMass (μ c) (M c) s := by
  unfold inclusionMass
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro ω _
  change (if s ⊆ M c ω then θ c * μ c ω else 0) =
    θ c * (if s ⊆ M c ω then μ c ω else 0)
  by_cases h : s ⊆ M c ω <;> simp [h]

omit [Fintype ι] in
theorem marginalMass_mixture (θ : C → ℝ) (μ : C → Ω → ℝ)
    (M : C → Ω → Finset ι) (i : ι) :
    marginalMass (mixtureWeights θ μ) (mixtureSet M) i =
      ∑ c, θ c * marginalMass (μ c) (M c) i := by
  exact inclusionMass_mixture θ μ M {i}

omit [DecidableEq ι] [Fintype ι] in
theorem homogeneousMoment_mixture (θ : C → ℝ) (μ : C → Ω → ℝ)
    (M : C → Ω → Finset ι) (j : ℕ) (b : ι → ℝ) :
    homogeneousMoment (mixtureWeights θ μ) (mixtureSet M) j b =
      ∑ c, θ c * homogeneousMoment (μ c) (M c) j b := by
  simp only [homogeneousMoment, mixtureWeights, mixtureSet, Fintype.sum_prod_type,
    Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] [Fintype ι] in
theorem generatingPolynomial_coeff_mixture (θ : C → ℝ) (μ : C → Ω → ℝ)
    (M : C → Ω → Finset ι) (j : ℕ) (b : ι → ℝ) :
    (generatingPolynomial (mixtureWeights θ μ) (mixtureSet M) b).coeff j =
      ∑ c, θ c * (generatingPolynomial (μ c) (M c) b).coeff j := by
  simp_rw [generatingPolynomial_coeff]
  exact homogeneousMoment_mixture θ μ M j b

end PoissonReserve
