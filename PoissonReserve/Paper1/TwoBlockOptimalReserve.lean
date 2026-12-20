module

public import PoissonReserve.Paper1.TwoBlockOptimalMixedPair
public import PoissonReserve.Paper1.TwoBlockOptimalSamePair
public import PoissonReserve.Paper1.TwoBlockOptimalProfile
public import PoissonReserve.Paper1.TwoBlockOptimalPolynomialBounds
public import PoissonReserve.Paper1.TwoSevenAll

@[expose] public section

/-! The sharp factorial-reserve bound for `(s,d) = (2,7)`. -/

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

theorem rank_four_quadratic_bounds (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 8) (hB : Fintype.card B = 2)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (T : Finset E)
    (hT : compatibleSet (physicalCompatible net.toPhysicalIncidence) T) (h4 : T.card = 4)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (2 * (∑ S ∈ T.powersetCard 2, markedInclusion net emb 7 t S * monomial S w) ≤
      ((349 / 1680 + t / 252) * ∑ a ∈ T, w a) ^ 2 * degreeProfile twoBlockOptimalReserve 2) ∧
    (2 * (∑ S ∈ T.powersetCard 2, markedRedirectionInclusion net emb t S * monomial S w) ≤
      ((9 / 56 + 79 * t / 1680) * ∑ a ∈ T, w a) ^ 2 * degreeProfile twoBlockOptimalReserve 2) := by
  classical
  obtain ⟨u, e, v, f, hue, huv, huf, hev, hef, hvf, rfl, hse, hsf, hne, hru, hrv⟩ :=
    four_layout net.toPhysicalIncidence hB T hT h4
  have hsym : ({v, f, u, e} : Finset E) = {u, e, v, f} := by
    ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hT' : compatibleSet (physicalCompatible net.toPhysicalIncidence) {v, f, u, e} := by rwa [hsym]
  have h4' : ({v, f, u, e} : Finset E).card = 4 := by rwa [hsym]
  have hre := rank_four_requester net emb hB hV u e v f hT h4 hse hne hru
  have hrf := rank_four_requester net emb hB hV v f u e hT' h4' hsf hne.symm hrv
  have hU := two_block_pair hB _ _ hne
  have hU' := two_block_pair hB _ _ hne.symm
  have huec : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e} :=
    compatibleSet_subset hT (by simp [Finset.insert_subset_iff])
  have hvfc : compatibleSet (physicalCompatible net.toPhysicalIncidence) {v, f} :=
    compatibleSet_subset hT (by simp [Finset.insert_subset_iff])
  have rq₁ := rescue_same_pair_exact net emb hV t _ _ hne hU u e hue huec rfl hse hru hre
  have rd₁ := redirection_same_pair_exact net emb hV t _ _ hne hU u e hue huec rfl hse hru hre
  have rq₆ := rescue_same_pair_exact net emb hV t _ _ hne.symm hU' v f hvf hvfc rfl hsf hrv hrf
  have rd₆ := redirection_same_pair_exact net emb hV t _ _ hne.symm hU' v f hvf hvfc rfl hsf hrv hrf
  obtain ⟨rq₂, rd₂⟩ := private_pair_integrands net emb hV t _ _ hne hU u e v f hue huv huf hev hef hvf
    hT rfl hse rfl hsf hru hre hrv hrf
  obtain ⟨rq₃, rd₃⟩ := mixed_pair_integrands net emb hV t _ _ hne hU u e v f hue huv huf hev hef hvf
    hT rfl hse rfl hsf hru hre hrv hrf
  obtain ⟨rq₄, rd₄⟩ := mixed_pair_integrands net emb hV t _ _ hne.symm hU' v f u e hvf huv.symm
    hev.symm huf.symm hef.symm hue hT' rfl hsf rfl hse hrv hrf hru hre
  rw [Finset.pair_comm v e] at rq₄ rd₄
  obtain ⟨rq₅, rd₅⟩ := shared_pair_integrands net emb hV t _ _ hne hU u e v f hue huv huf hev hef hvf
    hT rfl hse rfl hsf hru hre hrv hrf
  simp only [sum_pc_two_four hue huv huf hev hef hvf, monomial_two hue, monomial_two huv,
    monomial_two huf, monomial_two hev, monomial_two hef, monomial_two hvf,
    sum_four_eq hue huv huf hev hef hvf]
  constructor
  · rw [rq₁, rq₂, rq₃, rq₄, rq₅, rq₆]
    convert rescue_four_pair_polynomials t (w u) (w e) (w v) (w f) ht0 ht1 (hw u) (hw e) (hw v) (hw f)
      using 1 <;> simp [degreeProfile, Finset.prod_range_succ] <;> ring
  · rw [rd₁, rd₂, rd₃, rd₄, rd₅, rd₆]
    convert redirection_four_pair_polynomials t (w u) (w e) (w v) (w f) ht0 ht1 (hw u) (hw e) (hw v) (hw f)
      using 1 <;> simp [degreeProfile, Finset.prod_range_succ] <;> ring

theorem rescue27_exact_reserve.{u} : Rescue27.{u} (2 * twoBlockOptimalReserve) := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb hV hB t ht ht1
  have hγ : (2 * twoBlockOptimalReserve) / (Fintype.card B : ℝ) = twoBlockOptimalReserve := by
    rw [hB]; norm_num [twoBlockOptimalReserve]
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
    have h := optimal_profile hB (markedPathWeight net emb 7 t) (markedPathOutput net emb)
      (markedPath_lawCompatible net emb 7 t) (rescue27_hyp net emb hV t ht ht1 hB)
      (fun T hT h4 w hw => (rank_four_quadratic_bounds net emb hV hB t ht ht1 T hT h4 w hw).1) w hw j
      (by omega) hj
    rw [div_mul_eq_mul_div, le_div_iff₀ hf]
    linarith
  · intro w j hj
    exact markedPath_coefficient_above_rank net emb 7 t w j
      (lt_of_le_of_lt (min_le_left _ _) (by rw [hr]; exact hj))

theorem redirection27_exact_reserve.{u} : Redirection27.{u} (2 * twoBlockOptimalReserve) := by
  intro E B R V _ _ _ _ _ _ _ _ _ net emb hV hB h h0 h1
  have hγ : (2 * twoBlockOptimalReserve) / (Fintype.card B : ℝ) = twoBlockOptimalReserve := by
    rw [hB]; norm_num [twoBlockOptimalReserve]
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
    have hh := optimal_profile hB (markedRedirectionWeight net emb h)
      (markedRedirectionPathOutput net emb) (markedRedirection_lawCompatible net emb h)
      (repair27_hyp net emb hV h h0 h1 hB)
      (fun T hT h4 w hw => (rank_four_quadratic_bounds net emb hV hB h h0 h1 T hT h4 w hw).2) w hw j (by omega) hj
    rw [div_mul_eq_mul_div, le_div_iff₀ hf]
    linarith
  · intro w j hj
    exact markedRedirection_coefficient_above_rank net emb 7 j hV
      (lt_of_le_of_lt (min_le_left _ _) (by rw [hr]; exact hj)) h w

end PoissonReserve.Paper1
