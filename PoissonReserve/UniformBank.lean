module

public import PoissonReserve.BankMaclaurin

/-!
# Finite-law bridge for exact bank inclusions

For an actual finite probability law of compatible subsets, the exact
inclusion formula 1/D is sufficient to derive the full kappa, Poisson and
reserve bounds using compression and Maclaurin. The formula is a concrete
probabilistic input, not a moment inequality. No particular uniform matching
sampler or owner/completion construction is identified in this module.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem monomial_zero_outside_support (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ¬ s ⊆ support x) : monomial s x = 0 := by
  obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hs
  have hnot : ¬ 0 < x i := by simpa [support] using hni
  have hzero : x i = 0 := le_antisymm (le_of_not_gt hnot) (hx i)
  rw [monomial_factor s x hi, hzero, zero_mul]

omit [DecidableEq ι] in
theorem compatibleSupport_finset {R : ι → ι → Prop} (x : ι → ℝ)
    (hR : compatibleSupport R x) : compatibleSet R (support x) := by
  intro i hi j hj hij
  exact hR i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij

omit [DecidableEq ι] in
theorem sum_on_positive_support (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ support x, x i = intensity x := by
  unfold support intensity
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < x i
  · simp [hi]
  · have hz : x i = 0 := le_antisymm (le_of_not_gt hi) (hx i)
    simp [hz]

theorem compatible_monomial_sum_on_support {R : ι → ι → Prop}
    (x : ι → ℝ) (h : ℕ) (hx : ∀ i, 0 ≤ x i) (hR : compatibleSupport R x) :
    (∑ s ∈ compatibleDegreeFamily R h, monomial s x) =
      elementaryCoefficient (support x) x h := by
  classical
  have hsub : (support x).powersetCard h ⊆ compatibleDegreeFamily R h := by
    intro s hs
    obtain ⟨hss, hcard⟩ := Finset.mem_powersetCard.mp hs
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hcard⟩,
      compatibleSet_subset (compatibleSupport_finset x hR) hss⟩
  unfold elementaryCoefficient
  symm
  apply Finset.sum_subset hsub
  intro s hs hnot
  apply monomial_zero_outside_support s x hx
  intro hss
  exact hnot (Finset.mem_powersetCard.mpr
    ⟨hss, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2⟩)

theorem compatible_bank_polynomial {R : ι → ι → Prop}
    (x : ι → ℝ) (d : ℝ) (h : ℕ) (hx : ∀ i, 0 ≤ x i) (hR : compatibleSupport R x) :
    cliquePolynomial (compatibleDegreeFamily R h) (fun _ => 1 / bankDenominator d h) x =
      bankElementaryCoeff (support x) x d h := by
  unfold cliquePolynomial
  rw [← Finset.mul_sum, compatible_monomial_sum_on_support x h hx hR]
  by_cases hh : h ≤ (support x).card
  · rw [bankElementaryCoeff, ite_eq_left hh]
    ring
  · rw [bankElementaryCoeff, ite_eq_right hh,
      elementaryCoefficient_above_card (support x) x h (Nat.lt_of_not_ge hh)]
    ring

variable {Ω : Type*} [Fintype Ω]

omit [Fintype ι] in
theorem bank_inclusions_marginal {R : ι → ι → Prop}
    (mu : Ω → ℝ) (M : Ω → Finset ι) (d : ℝ)
    (hinc : ∀ s, compatibleSet R s → inclusionMass mu M s = 1 / bankDenominator d s.card)
    (i : ι) : marginalMass mu M i = 1 / d := by
  have hi : compatibleSet R {i} := by simp [compatibleSet]
  unfold marginalMass
  rw [hinc {i} hi]
  simp [bankDenominator]

theorem bank_inclusions_clique {R : ι → ι → Prop}
    (mu : Ω → ℝ) (M : Ω → Finset ι) (d : ℝ)
    (hM : lawCompatible R mu M)
    (hinc : ∀ s, compatibleSet R s → inclusionMass mu M s = 1 / bankDenominator d s.card)
    (h : ℕ) (b : ι → ℝ) :
    homogeneousMoment mu M h b =
      cliquePolynomial (compatibleDegreeFamily R h) (fun _ => 1 / bankDenominator d h) b := by
  classical
  rw [homogeneousMoment_cliquePolynomial mu M hM h b]
  unfold cliquePolynomial
  apply Finset.sum_congr rfl
  intro s hs
  rw [hinc s (compatibleDegreeFamily_compatible R h s hs),
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2]

/-- Full coefficient bound for a finite law with the exact bank inclusion formula. -/
theorem uniformBank_coeff_kappa {R : ι → ι → Prop}
    (mu : Ω → ℝ) (M : Ω → Finset ι) (d : ℝ) (nu h : ℕ)
    (hmu : probabilityWeights mu) (hM : lawCompatible R mu M)
    (hinc : ∀ s, compatibleSet R s → inclusionMass mu M s = 1 / bankDenominator d s.card)
    (hnu : 0 < nu) (hrank : ∀ s, compatibleSet R s → s.card ≤ nu)
    (hd : 2 * (nu : ℝ) < d) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (generatingPolynomial mu M b).coeff h ≤
      bankKappa d nu h * (∑ i, marginalMass mu M i * b i) ^ h / (h.factorial : ℝ) := by
  by_cases hh0 : h = 0
  · subst h
    rw [generatingPolynomial_coeff_zero mu M hmu]
    simp [bankKappa_zero]
  have hbound : ∀ y, (∀ i, 0 ≤ y i) → compatibleSupport R y →
      cliquePolynomial (compatibleDegreeFamily R h) (fun _ => 1 / bankDenominator d h) y ≤
        bankKappa d nu h * (intensity y / d) ^ h / (h.factorial : ℝ) := by
    intro y hy hRy
    rw [compatible_bank_polynomial y d h hy hRy]
    have h := bankElementaryCoeff_rank_bound (support y) y d nu h hnu
      (hrank (support y) (compatibleSupport_finset y hRy)) (fun i _ => hy i) hd
    rw [sum_on_positive_support y hy] at h
    exact h
  have hmass : (∑ i, marginalMass mu M i * b i) = intensity b / d := by
    simp_rw [bank_inclusions_marginal mu M d hinc]
    rw [← Finset.mul_sum]
    unfold intensity
    ring
  rw [generatingPolynomial_coeff, bank_inclusions_clique mu M d hM hinc h b, hmass]
  exact clique_polynomial_bound (compatibleDegreeFamily R h)
    (fun _ => 1 / bankDenominator d h) (compatibleDegreeFamily_compatible R h)
    (fun mass => bankKappa d nu h * (mass / d) ^ h / (h.factorial : ℝ)) hbound b hb

theorem uniformBank_coeff_poisson {R : ι → ι → Prop}
    (mu : Ω → ℝ) (M : Ω → Finset ι) (d : ℝ) (nu h : ℕ)
    (hmu : probabilityWeights mu) (hM : lawCompatible R mu M)
    (hinc : ∀ s, compatibleSet R s → inclusionMass mu M s = 1 / bankDenominator d s.card)
    (hnu : 0 < nu) (hrank : ∀ s, compatibleSet R s → s.card ≤ nu)
    (hd : 2 * (nu : ℝ) < d) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (generatingPolynomial mu M b).coeff h ≤
      (∑ i, marginalMass mu M i * b i) ^ h / (h.factorial : ℝ) := by
  have hmass : 0 ≤ ∑ i, marginalMass mu M i * b i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (marginalMass_nonneg mu M hmu.1 i) (hb i)
  exact (uniformBank_coeff_kappa mu M d nu h hmu hM hinc hnu hrank hd b hb).trans
    (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg hmass h) (bankKappa_le_one d nu hnu hd h))
      (Nat.cast_nonneg _))

theorem uniformBank_coeff_reserve {R : ι → ι → Prop}
    (mu : Ω → ℝ) (M : Ω → Finset ι) (d : ℝ) (nu h : ℕ)
    (hmu : probabilityWeights mu) (hM : lawCompatible R mu M)
    (hinc : ∀ s, compatibleSet R s → inclusionMass mu M s = 1 / bankDenominator d s.card)
    (hnu : 2 ≤ nu) (hrank : ∀ s, compatibleSet R s → s.card ≤ nu)
    (hd : 2 * (nu : ℝ) < d) (hh : 2 ≤ h) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (generatingPolynomial mu M b).coeff h ≤
      (1 - (d - 2 * nu) / ((nu : ℝ) * (d - 2))) *
        (∑ i, marginalMass mu M i * b i) ^ h / (h.factorial : ℝ) := by
  have hmass : 0 ≤ ∑ i, marginalMass mu M i * b i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (marginalMass_nonneg mu M hmu.1 i) (hb i)
  exact (uniformBank_coeff_kappa mu M d nu h hmu hM hinc (by omega) hrank hd b hb).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bankKappa_reserve d nu h hnu hd hh) (pow_nonneg hmass h))
      (Nat.cast_nonneg _))

end PoissonReserve
