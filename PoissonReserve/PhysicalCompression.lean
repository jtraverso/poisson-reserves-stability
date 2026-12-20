module

public import PoissonReserve.PhysicalRestriction


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

section Restriction
variable {E M : Type*} [Fintype E] [DecidableEq E] [CommMonoid M]

def restrictedSet (S X : Finset E) : Finset S :=
  Finset.univ.filter (fun e : S => e.val ∈ X)

omit [Fintype E] in
theorem prod_restrictedSet (S X : Finset E) (F : E → M)
    (hF : ∀ e, e ∉ S → F e = 1) :
    (∏ e ∈ restrictedSet S X, F e.val) = ∏ e ∈ X, F e := by
  calc
    _ = ∏ e ∈ X.filter (fun e => e ∈ S), F e := by
      apply Finset.prod_bij (fun e _ => e.val)
      · intro e he
        have he' : e.val ∈ X := by simpa [restrictedSet] using he
        exact Finset.mem_filter.mpr ⟨he', e.property⟩
      · intro e _ f _ hef
        exact Subtype.ext hef
      · intro e he
        have hx := (Finset.mem_filter.mp he).1
        have hs := (Finset.mem_filter.mp he).2
        refine ⟨⟨e, hs⟩, ?_, rfl⟩
        simpa [restrictedSet] using hx
      · intro e _
        rfl
    _ = _ := by
      apply Finset.prod_subset (Finset.filter_subset _ X)
      intro e he hnot
      apply hF e
      intro hs
      exact hnot (Finset.mem_filter.mpr ⟨he, hs⟩)

end Restriction

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

omit [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem physicalRestrictionOutput_eq (net : PhysicalIncidence E B R)
    (S : Finset E) (ω : PhysicalSample B R) :
    physicalRestrictionOutput net S ω = restrictedSet S (physicalOutput net ω) := by
  ext e
  simp [physicalRestrictionOutput, coordinateOutput, restrictedSet, physicalOutput]

theorem generatingPolynomial_physical_restrict (net : PhysicalIncidence E B R)
    (h : ℝ) (S : Finset E) (b : E → ℝ) (hb : ∀ e, e ∉ S → b e = 0) :
    generatingPolynomial (physicalWeight net h) (physicalOutput net) b =
      generatingPolynomial (physicalWeight net h) (physicalRestrictionOutput net S) (fun e : S => b e.val) := by
  unfold generatingPolynomial
  apply Finset.sum_congr rfl
  intro ω _
  rw [physicalRestrictionOutput_eq]
  congr 1
  symm
  apply prod_restrictedSet S (physicalOutput net ω)
    (fun e => 1 + Polynomial.C (b e) * Polynomial.X)
  intro e he
  simp [hb e he]

theorem physical_coefficient_restrict (net : PhysicalIncidence E B R)
    (h : ℝ) (S : Finset E) (hS : compatibleSet (physicalCompatible net) S)
    (b : E → ℝ) (hb : ∀ e, e ∉ S → b e = 0) (j : ℕ) :
    (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff j =
      arrayCoefficient (redirectionInclusion (restrictIncidence net S hS) h) (fun e : S => b e.val) j := by
  rw [generatingPolynomial_physical_restrict net h S b hb,
    ← arrayCoefficient_generatingPolynomial]
  have hq : inclusionMass (physicalWeight net h) (physicalRestrictionOutput net S) =
      redirectionInclusion (restrictIncidence net S hS) h := by
    funext A
    exact physicalRestriction_inclusion net S hS h A
  rw [hq]

omit [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem physical_output_rank (net : PhysicalIncidence E B R) (ω : PhysicalSample B R) :
    (physicalOutput net ω).card ≤ 2*Fintype.card B := by
  have hS : compatibleSet (physicalCompatible net) (physicalOutput net ω) := by
    intro e he f hf hef
    exact physical_selected_compatible net ω e f he hf hef
  have hr := R018.compatible_support_rank
    (restrictIncidence net _ hS).source (restrictIncidence net _ hS).column
    (restrictIncidence net _ hS).columnInjective
  simpa using hr

omit [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem compatible_support_set (net : PhysicalIncidence E B R) (b : E → ℝ)
    (hb : compatibleSupport (physicalCompatible net) b) :
    compatibleSet (physicalCompatible net) (support b) := by
  intro e he f hf hef
  exact hb e f (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hef

omit [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem activity_zero_off_support (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    ∀ e, e ∉ support b → b e = 0 := by
  intro e he
  have hn : ¬0 < b e := by simpa [support] using he
  linarith [hb e]

omit [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem activity_sum_support (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (∑ e : support b, b e.val) = ∑ e, b e := by
  calc
    _ = ∑ e ∈ support b, b e := by
      exact Finset.sum_coe_sort (support b) b
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      exact activity_zero_off_support b hb e he

omit [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem arrayCoefficient_above_rank (q : Finset E → ℝ) (b : E → ℝ) (j : ℕ)
    (hj : Fintype.card E < j) : arrayCoefficient q b j = 0 := by
  unfold arrayCoefficient
  apply Finset.sum_eq_zero
  intro A _
  have ha := Finset.card_le_univ A
  simp [show A.card ≠ j by omega]

theorem physical_profile_compatible (net : PhysicalIncidence E B R)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (D θ : ℝ)
    (hbound : LocalIncidenceBudgetBound h θ) (hθ : 0 ≤ θ)
    (hD : 2*(Fintype.card B : ℝ)+2 ≤ D)
    (hrank : 2*(Fintype.card B : ℝ) ≤ D*(1-θ))
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (hcomp : compatibleSupport (physicalCompatible net) b)
    (j : ℕ) (hj : j ≤ 2*Fintype.card B) :
    (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff j ≤
      ((((3+h)/18)*(∑ e, b e))^j/(Nat.factorial j : ℝ))*degreeProfile (1/D) j := by
  let S := support b
  have hS := compatible_support_set net b hcomp
  let small := restrictIncidence net S hS
  have hr := R018.compatible_support_rank small.source small.column small.columnInjective
  have hr' : (Fintype.card S : ℝ) ≤ 2*(Fintype.card B : ℝ) := by exact_mod_cast hr
  rw [physical_coefficient_restrict net h S hS b (activity_zero_off_support b hb) j]
  by_cases hjs : j ≤ Fintype.card S
  · have hc := redirection_profile_of_local small h h0 h1 D θ hbound hθ
      (by linarith) (hr'.trans hrank) (fun e : S => b e.val) (fun e => hb e.val) j hjs
    rw [activity_sum_support b hb] at hc
    exact hc
  · rw [arrayCoefficient_above_rank _ _ j (by omega)]
    have hD0 : 0 < D := by have := Nat.cast_nonneg (α := ℝ) (Fintype.card B); linarith
    have hj' : (j : ℝ) ≤ D := by
      have hcast : (j : ℝ) ≤ 2*(Fintype.card B : ℝ) := by exact_mod_cast hj
      linarith
    have hp := degreeProfile_nonneg (1/D) j (by positivity)
      (by simpa only [one_div, ← div_eq_mul_inv] using (div_le_one hD0).2 hj')
    have hbsum : 0 ≤ ∑ e, b e := Finset.sum_nonneg (fun e _ => hb e)
    have hb0 : 0 ≤ ((3+h)/18)*(∑ e, b e) := by positivity
    exact mul_nonneg (div_nonneg (pow_nonneg hb0 j) (Nat.cast_nonneg _)) hp

/-- All-degree Poisson profile for one physical sampler and arbitrary activities.
Compression can choose a different support at each degree. -/
theorem physical_profile_of_local (net : PhysicalIncidence E B R)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (D θ : ℝ)
    (hbound : LocalIncidenceBudgetBound h θ) (hθ : 0 ≤ θ)
    (hD : 2*(Fintype.card B : ℝ)+2 ≤ D)
    (hrank : 2*(Fintype.card B : ℝ) ≤ D*(1-θ))
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (j : ℕ) (hj : j ≤ 2*Fintype.card B) :
    (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff j ≤
      ((((3+h)/18)*(∑ e, b e))^j/(Nat.factorial j : ℝ))*degreeProfile (1/D) j := by
  have hM := physical_lawCompatible net h
  have hF : AffineConflict (homogeneousMoment (physicalWeight net h) (physicalOutput net) j)
      (physicalCompatible net) := by
    have heq : homogeneousMoment (physicalWeight net h) (physicalOutput net) j =
        cliquePolynomial (compatibleDegreeFamily (physicalCompatible net) j)
          (inclusionMass (physicalWeight net h) (physicalOutput net)) := by
      funext x
      exact homogeneousMoment_cliquePolynomial _ _ hM j x
    rw [heq]
    exact affineConflict_cliquePolynomial _ _ (compatibleDegreeFamily_compatible _ j)
  rw [generatingPolynomial_coeff]
  apply bound_from_compatible_support hF
    (fun x => ((((3+h)/18)*x)^j/(Nat.factorial j : ℝ))*degreeProfile (1/D) j) _ b hb
  intro c hc hcompat
  rw [← generatingPolynomial_coeff]
  exact physical_profile_compatible net h h0 h1 D θ hbound hθ hD hrank c hc hcompat j hj

theorem physical_profile_46 (net : PhysicalIncidence E B R)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : 1 ≤ Fintype.card B)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (j : ℕ) (hj : j ≤ 2*Fintype.card B) :
    (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff j ≤
      ((((3+h)/18)*(∑ e, b e))^j/(Nat.factorial j : ℝ))*
        degreeProfile (1/(46*(Fintype.card B : ℝ))) j := by
  have hs' : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast hs
  apply physical_profile_of_local net h h0 h1 _ (241/252) _ (by norm_num)
    (by linarith) (by nlinarith) b hb j hj
  intro i k o z y v q hadm
  exact R018.conditional_incidence_budget i k o z y v q h h0 h1 hadm

theorem physical_coefficient_above_rank (net : PhysicalIncidence E B R)
    (h : ℝ) (b : E → ℝ) (j : ℕ) (hj : 2*Fintype.card B < j) :
    (generatingPolynomial (physicalWeight net h) (physicalOutput net) b).coeff j = 0 := by
  rw [generatingPolynomial_coeff]
  unfold homogeneousMoment
  apply Finset.sum_eq_zero
  intro ω _
  have he : (physicalOutput net ω).powersetCard j = ∅ := by
    exact Finset.powersetCard_eq_empty.mpr (lt_of_le_of_lt (physical_output_rank net ω) hj)
  simp [he]

end PoissonReserve.R019
