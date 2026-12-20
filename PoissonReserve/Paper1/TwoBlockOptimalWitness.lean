module

public import PoissonReserve.Paper1.TwoBlockOptimalReserve
public import PoissonReserve.Paper1.SectionFourFactsBridge27
public import PoissonReserve.Paper1.WitnessP8Net

@[expose] public section

/-! An explicit sharp witness for the two-block reserve with bank parameter seven. -/

noncomputable section
namespace PoissonReserve.Paper1
open R019 SectionFour

local instance : Nonempty (BankState (Fin 8)) := WitnessP8.bankState_nonempty 7 (by decide)

private def witnessVertices : (TR ⊕ (TB × Bool)) ≃ Fin 8 :=
  (Fintype.equivFin _).trans (finCongr (by simp))

def optimalWitnessEmbedding : PhysicalVertexEmbedding TB TR (Fin 8) where
  rowVertex := ⟨fun r => witnessVertices (.inl r), fun _ _ h => Sum.inl.inj (witnessVertices.injective h)⟩
  columnVertex := ⟨fun p => witnessVertices (.inr p), fun _ _ h => Sum.inr.inj (witnessVertices.injective h)⟩
  disjoint := by
    intro r b c h
    have he := witnessVertices.injective h
    cases he

private def witnessWeights : Fin 4 → ℝ := ![57358, 67553, 57358, 67553]

def optimalWitnessLoad : TE → ℝ := tLoad witnessWeights

theorem optimalWitnessLoad_nonneg : ∀ i, 0 ≤ optimalWitnessLoad i :=
  tLoad_nonneg _ (by intro i; fin_cases i <;> norm_num [witnessWeights])

private theorem witnessSupport_eq : S27 = {sel 0, sel 1, sel 2, sel 3} := by decide +kernel

theorem optimalWitness_rescue_equality :
    let μ := markedPathWeight n27 optimalWitnessEmbedding 7 0
    let M := markedPathOutput n27 optimalWitnessEmbedding
    2 * (generatingPolynomial μ M optimalWitnessLoad).coeff 2 =
      (1 - twoBlockOptimalReserve) * lawIntensity μ M optimalWitnessLoad ^ 2 := by
  dsimp only
  classical
  let u := sel 0
  let e := sel 1
  let v := sel 2
  let f := sel 3
  have hU : (Finset.univ : Finset TB) = {0, 1} := by decide +kernel
  have hU' : (Finset.univ : Finset TB) = {1, 0} := by decide +kernel
  have hne : (0 : TB) ≠ 1 := by decide
  have hT : compatibleSet (physicalCompatible n27.toPhysicalIncidence) {u, e, v, f} := by
    rw [← witnessSupport_eq]; exact S27_compatible
  have hsym : ({v, f, u, e} : Finset TE) = {u, e, v, f} := by decide +kernel
  have hT' : compatibleSet (physicalCompatible n27.toPhysicalIncidence) {v, f, u, e} := by rwa [hsym]
  have hue : u ≠ e := by decide
  have huv : u ≠ v := by decide
  have huf : u ≠ f := by decide
  have hev : e ≠ v := by decide
  have hef : e ≠ f := by decide
  have hvf : v ≠ f := by decide
  have hru : n27.requester u = none := by decide
  have hre : n27.requester e = some 1 := by decide
  have hrv : n27.requester v = none := by decide
  have hrf : n27.requester f = some 0 := by decide
  have cu : compatibleSet (physicalCompatible n27.toPhysicalIncidence) {u, e} :=
    compatibleSet_subset hT (by simp [Finset.insert_subset_iff])
  have cv : compatibleSet (physicalCompatible n27.toPhysicalIncidence) {v, f} :=
    compatibleSet_subset hT (by simp [Finset.insert_subset_iff])
  have q₁ := rescue_same_pair_exact n27 optimalWitnessEmbedding (by decide) 0 0 1 hne hU u e hue cu
    rfl rfl hru hre
  have q₂ := (private_pair_integrands n27 optimalWitnessEmbedding (by decide) 0 0 1 hne hU u e v f
    hue huv huf hev hef hvf hT rfl rfl rfl rfl hru hre hrv hrf).1
  have q₃ := (mixed_pair_integrands n27 optimalWitnessEmbedding (by decide) 0 0 1 hne hU u e v f
    hue huv huf hev hef hvf hT rfl rfl rfl rfl hru hre hrv hrf).1
  have q₄ := (mixed_pair_integrands n27 optimalWitnessEmbedding (by decide) 0 1 0 hne.symm hU' v f u e
    hvf huv.symm hev.symm huf.symm hef.symm hue hT' rfl rfl rfl rfl hrv hrf hru hre).1
  rw [Finset.pair_comm v e] at q₄
  have q₅ := (shared_pair_integrands n27 optimalWitnessEmbedding (by decide) 0 0 1 hne hU u e v f
    hue huv huf hev hef hvf hT rfl rfl rfl rfl hru hre hrv hrf).1
  have q₆ := rescue_same_pair_exact n27 optimalWitnessEmbedding (by decide) 0 1 0 hne.symm hU' v f hvf cv
    rfl rfl hrv hrf
  let μ := markedPathWeight n27 optimalWitnessEmbedding 7 0
  let M := markedPathOutput n27 optimalWitnessEmbedding
  let incl := markedInclusion n27 optimalWitnessEmbedding 7 0
  have hs : (∑ S ∈ (Finset.univ : Finset TE).powersetCard 2, incl S * monomial S optimalWitnessLoad) =
      ∑ S ∈ S27.powersetCard 2, incl S * monomial S optimalWitnessLoad := by
    symm
    apply Finset.sum_subset
    · intro S hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hS).2⟩
    · intro S hS hS'
      have hf := (Finset.mem_powersetCard.mp hS).2
      have hns : ¬ S ⊆ S27 := fun h => hS' (Finset.mem_powersetCard.mpr ⟨h, hf⟩)
      obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp hns
      rw [monomial, optimalWitnessLoad, Finset.prod_eq_zero hi (tLoad_off witnessWeights i hn), mul_zero]
  have hp (a : TE) : marginalMass μ M a = 349 / 1680 := by
    rw [show marginalMass μ M a = _ from markedPath_marginal_nat n27 optimalWitnessEmbedding 7
      (by decide) (by norm_num) 0 a]
    norm_num [rs27_p]
  have hΛ : lawIntensity μ M optimalWitnessLoad = (349/1680 : ℝ) * (57358 + 67553 + 57358 + 67553) := by
    simp only [lawIntensity, hp, ← Finset.mul_sum, optimalWitnessLoad, sum_tLoad]
    norm_num [Fin.sum_univ_succ, witnessWeights] <;> ring
  change 2 * (generatingPolynomial μ M optimalWitnessLoad).coeff 2 = _
  rw [generatingPolynomial_coeff, homogeneousMoment_inclusions]
  change 2 * (∑ S ∈ (Finset.univ : Finset TE).powersetCard 2, incl S * monomial S optimalWitnessLoad) = _
  rw [hs, witnessSupport_eq]
  change 2 * (∑ S ∈ ({u, e, v, f} : Finset TE).powersetCard 2, incl S * monomial S optimalWitnessLoad) = _
  dsimp only [incl]
  rw [sum_pc_two_four hue huv huf hev hef hvf, monomial_two hue, monomial_two huv,
    monomial_two huf, monomial_two hev, monomial_two hef, monomial_two hvf,
    q₁, q₂, q₃, q₄, q₅, q₆, hΛ]
  norm_num [u, e, v, f, optimalWitnessLoad, tLoad_sel, witnessWeights, twoBlockOptimalReserve]

theorem rescue27_le_optimal (γ : ℝ) (h : Rescue27.{0} (2 * γ)) : γ ≤ twoBlockOptimalReserve := by
  have hR := h TE TB TR (Fin 8) n27 optimalWitnessEmbedding (by decide) (by decide) 0 (by norm_num) (by norm_num)
  have hw := hR.profile optimalWitnessLoad optimalWitnessLoad_nonneg 2 (by decide)
  have hΛ : 0 < lawIntensity (markedPathWeight n27 optimalWitnessEmbedding 7 0)
      (markedPathOutput n27 optimalWitnessEmbedding) optimalWitnessLoad := by
    have hMarg (a : TE) : marginalMass (markedPathWeight n27 optimalWitnessEmbedding 7 0)
        (markedPathOutput n27 optimalWitnessEmbedding) a = 349 / 1680 := by
      have hp := markedPath_marginal_nat n27 optimalWitnessEmbedding 7 (by decide) (by norm_num) 0 a
      simp only [Nat.cast_ofNat] at hp
      rw [hp]
      norm_num [rs27_p]
    simp only [lawIntensity, hMarg, ← Finset.mul_sum, optimalWitnessLoad, sum_tLoad]
    norm_num [Fin.sum_univ_succ, witnessWeights]
  have hγ : (2 * γ) / (Fintype.card TB : ℝ) = γ := by norm_num
  rw [hγ] at hw
  simp [degreeProfile, Finset.prod_range_succ, Nat.factorial] at hw
  have heq := optimalWitness_rescue_equality
  dsimp only at heq
  have hh : (1 - twoBlockOptimalReserve) *
      lawIntensity (markedPathWeight n27 optimalWitnessEmbedding 7 0)
        (markedPathOutput n27 optimalWitnessEmbedding) optimalWitnessLoad ^ 2 ≤
      (1 - γ) * lawIntensity (markedPathWeight n27 optimalWitnessEmbedding 7 0)
        (markedPathOutput n27 optimalWitnessEmbedding) optimalWitnessLoad ^ 2 := by linarith
  exact sub_le_sub_iff_left 1 |>.mp (le_of_mul_le_mul_right hh (pow_pos hΛ 2))

theorem twoBlockOptimalReserve_isGreatest :
    IsGreatest {γ : ℝ | Rescue27.{0} (2 * γ) ∧ Redirection27.{0} (2 * γ)} twoBlockOptimalReserve :=
  ⟨⟨rescue27_exact_reserve, redirection27_exact_reserve⟩, fun γ h => rescue27_le_optimal γ h.1⟩

end PoissonReserve.Paper1
