module

public import PoissonReserve.Paper1.WitnessP8Bank

@[expose] public section

/-!
# P8 completed: the bank limit as a limit

`LEDGER-MATEMATICO.md`, P8: "Para `R_1` en ese mismo host, los factores exactos de banco tienden
a 1 por bancos impares admisibles crecientes. La cota uniforme pasa al límite."

* `markedRedirectionInclusion_le` (all networks, all compatible `S`, all `h ≥ 0`): the marked
  redirection inclusion is at most the auxiliary one (the bank event has mass `≤ 1`).  With
  `markedRedirectionInclusion_ge` this gives the two-sided bank bound
  `(1 - |S| 2^s/(|V|-1)) q^{V_h}(S) ≤ q^{R_h}(S) ≤ q^{V_h}(S)` (`markedRedirectionInclusion_bounds`),
  hence the exact bank factors tend to `1` as the bank grows, on every network.
* On the eight-block witness with odd banks `d = 2n + 513 → ∞`:
  `witness_bank_factor_tendsto` (`J_2^{R_1}/J_2^{V_1} → 1`),
  `witness_intensity_tendsto` (`Λ_d → (2/9)·2212`),
  `witness_normalized_tendsto` (`2 J_2^{R_1}/Λ_d² → 1 - (58/553)/8`, the auxiliary value).
-/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace PoissonReserve.Paper1.WitnessP8
open R019 R018

section Bank
variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

theorem markedBankEventMass_le_one [Nonempty (BankState V)] (D : OwnedColumnData B V)
    (S : Finset B) (A : BankState V → Prop) : markedBankEventMass D S A ≤ 1 := by
  classical
  have hp := markedBankWeight_probability D S
  unfold markedBankEventMass
  calc (∑ σ, if A σ then markedBankWeight D S σ else 0) ≤ ∑ σ, markedBankWeight D S σ :=
        Finset.sum_le_sum fun σ _ => by
          split_ifs
          · exact le_rfl
          · exact hp.1 σ
    _ = 1 := hp.2

/-- **Bank limit, upper side.** The marked redirection inclusion never exceeds the auxiliary
one. -/
theorem markedRedirectionInclusion_le [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (h : ℝ) (h0 : 0 ≤ h) :
    markedRedirectionInclusion net emb h S ≤
      inclusionMass (physicalWeight net.toPhysicalIncidence h) (physicalOutput net.toPhysicalIncidence) S := by
  classical
  have hphys := physical_repair_auxiliary_average net S hS 1 h
  rw [sub_self, repairGateAverage_one_zero, physicalInclusion_restrict_univ] at hphys
  rw [← hphys, markedRedirectionInclusion_disintegrate]
  unfold physicalRepairMajorantAverage
  apply Finset.sum_le_sum
  intro θ _
  have haux : 0 ≤ markedAuxiliaryWeight θ := markedAuxiliaryWeight_probability.1 θ
  by_cases hu : ∀ e ∈ S, physicalCanonical net θ.1 e
  · rw [if_pos hu, redirectionMarginalConditional_bank_factor net emb θ h S hS hu]
    apply mul_le_mul_of_nonneg_left _ haux
    have hP : 0 ≤ ∏ e ∈ S, physicalRepairMajorant net θ 1 h e := Finset.prod_nonneg fun e _ =>
      physicalRepairMajorant_nonneg net θ 1 h e (by norm_num) h0
    have hm := markedBankEventMass_le_one (markedOwnedColumnData net emb θ) Finset.univ
      (physicalRequirementEvent net emb θ S hS hu)
    calc (∏ e ∈ S, physicalRepairMajorant net θ 1 h e) *
          markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ
            (physicalRequirementEvent net emb θ S hS hu)
        ≤ (∏ e ∈ S, physicalRepairMajorant net θ 1 h e) * 1 := mul_le_mul_of_nonneg_left hm hP
      _ = _ := mul_one _
  · rw [if_neg hu]
    have hex : ∃ e ∈ S, ¬physicalCanonical net θ.1 e := by
      push Not at hu; exact hu
    obtain ⟨e, he, hue⟩ := hex
    have h0' : ∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
        redirectionMarginalConditional net emb θ σ h S = 0 := by
      apply Finset.sum_eq_zero; intro σ _
      rw [redirectionMarginalConditional_unrealized net emb θ σ h S e he hue, mul_zero]
    simp [h0']

/-- **Two-sided bank bound** on every network: the exact bank factor of a compatible set lies in
`[1 - |S| 2^s/(|V|-1), 1]` times the auxiliary inclusion. -/
theorem markedRedirectionInclusion_bounds [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (h : ℝ) (h0 : 0 ≤ h) (hV : 2 ≤ Fintype.card V) :
    (1 - (S.card : ℝ) * 2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1)) *
        inclusionMass (physicalWeight net.toPhysicalIncidence h) (physicalOutput net.toPhysicalIncidence) S
      ≤ markedRedirectionInclusion net emb h S ∧
    markedRedirectionInclusion net emb h S ≤
        inclusionMass (physicalWeight net.toPhysicalIncidence h) (physicalOutput net.toPhysicalIncidence) S :=
  ⟨markedRedirectionInclusion_ge net emb S hS h h0 hV, markedRedirectionInclusion_le net emb S hS h h0⟩

/-- Coefficient form of the upper side: `J_j^{R_h} ≤ J_j^{V_h}` for nonnegative loads. -/
theorem markedRedirection_coeff_le [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (h : ℝ) (h0 : 0 ≤ h) (j : ℕ) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (generatingPolynomial (markedRedirectionWeight net emb h)
        (markedRedirectionPathOutput net emb) w).coeff j ≤
      (generatingPolynomial (physicalWeight net.toPhysicalIncidence h)
        (physicalOutput net.toPhysicalIncidence) w).coeff j := by
  have hcmp := generatingCoefficient_compare_on_compatible (physicalCompatible net.toPhysicalIncidence)
    (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb)
    (physicalWeight net.toPhysicalIncidence h) (physicalOutput net.toPhysicalIncidence)
    (markedRedirection_lawCompatible net emb h) (physical_lawCompatible net.toPhysicalIncidence h)
    w hw j 1 (by
      intro A hA _
      rw [one_mul]
      exact markedRedirectionInclusion_le net emb A hA h h0)
  rwa [one_mul] at hcmp

end Bank

/-! ## The witness along growing odd banks -/

/-- Odd banks `d = 2n + 513` (so `d > 512`, `d ≥ 31`). -/
def dN (n : ℕ) : ℕ := 2 * n + 513

theorem dN_ge (n : ℕ) : 31 ≤ dN n := by unfold dN; omega
theorem dN_gt (n : ℕ) : 512 < dN n := by unfold dN; omega
theorem dN_odd (n : ℕ) : dN n % 2 = 1 := by unfold dN; omega

set_option quotPrecheck false

/-- Degree-two coefficient of `R_1` on the witness with bank `d + 1` (notation, not a definition,
so that every statement is about the literal coefficient). -/
local notation "coeffD" d:max hd:max hodd:max => (haveI := bankState_nonempty d hodd
  (generatingPolynomial (markedRedirectionWeight wNet (wEmb d hd) 1)
    (markedRedirectionPathOutput wNet (wEmb d hd)) wLoad).coeff 2)

/-- Intensity of `R_1` on the witness with bank `d + 1`. -/
local notation "intensityD" d:max hd:max hodd:max => (haveI := bankState_nonempty d hodd
  lawIntensity (markedRedirectionWeight wNet (wEmb d hd) 1)
    (markedRedirectionPathOutput wNet (wEmb d hd)) wLoad)

theorem aux_coeff_two_value : (generatingPolynomial (physicalWeight wNet.toPhysicalIncidence 1)
      (physicalOutput wNet.toPhysicalIncidence) wLoad).coeff 2 = 9657592 / 81 := by
  rw [aux_coeff_two]; norm_num

theorem coeffD_le (d : ℕ) (hd : 31 ≤ d) (hodd : d % 2 = 1) :
    (coeffD d hd hodd) ≤ 9657592 / 81 := by
  have h := (haveI := bankState_nonempty d hodd
    markedRedirection_coeff_le wNet (wEmb d hd) 1 (by norm_num) 2 wLoad wLoad_nonneg)
  rw [aux_coeff_two_value] at h
  exact h

theorem coeffD_ge (d : ℕ) (hd : 31 ≤ d) (hd512 : 512 < d) (hodd : d % 2 = 1) :
    (1 - 512 / (d : ℝ)) * (9657592 / 81) ≤ (coeffD d hd hodd) := by
  obtain ⟨hlow, -⟩ := marked_degree_two_bank_limit d hd hd512 hodd
  norm_num at hlow ⊢
  linarith

theorem intensityD_eq (d : ℕ) (hd : 31 ≤ d) (hodd : d % 2 = 1) :
    (intensityD d hd hodd) = R016.redirectionMarginal (d : ℝ) 1 * 2212 :=
  haveI := bankState_nonempty d hodd
  witness_intensity d hd

local notation "coeffR" n:max => coeffD (dN n) (dN_ge n) (dN_odd n)
local notation "intensityR" n:max => intensityD (dN n) (dN_ge n) (dN_odd n)

theorem coeffR_le (n : ℕ) : (coeffR n) ≤ 9657592 / 81 := coeffD_le _ _ (dN_odd n)

theorem coeffR_ge (n : ℕ) : (1 - 512 / (dN n : ℝ)) * (9657592 / 81) ≤ (coeffR n) :=
  coeffD_ge _ _ (dN_gt n) (dN_odd n)

theorem intensityR_eq (n : ℕ) : (intensityR n) = R016.redirectionMarginal (dN n : ℝ) 1 * 2212 :=
  intensityD_eq _ _ (dN_odd n)

theorem dN_real (n : ℕ) : (dN n : ℝ) = 2 * n + 513 := by unfold dN; push_cast; ring

theorem inv_dN_le (n : ℕ) : 1 / (dN n : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
  rw [dN_real]
  apply one_div_le_one_div_of_le (by positivity)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem tendsto_inv_dN : Tendsto (fun n => 1 / (dN n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => ?_) inv_dN_le
  rw [dN_real]; positivity

/-- `2/9 - 1/d ≤ m_d ≤ 2/9` for the redirection marginal at `h = 1`. -/
theorem marginal_bracket (d : ℝ) (hd : 5 ≤ d) :
    2/9 - 1/d ≤ R016.redirectionMarginal d 1 ∧ R016.redirectionMarginal d 1 ≤ 2/9 := by
  refine ⟨?_, (marginal_le d hd).2⟩
  have hd0 : 0 < d := by linarith
  have hX : 3 / (8 * d * (d - 2)) ≤ 3 / (8 * d) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have e1 : 1 / (24 * d) = (1/24) * (1/d) := by field_simp
  have e2 : 3 / (8 * d) = (3/8) * (1/d) := by field_simp
  have hpos : 0 < 1 / d := by positivity
  unfold R016.redirectionMarginal R016.gainFactor
  rw [e1]
  nlinarith

theorem tendsto_marginal :
    Tendsto (fun n => R016.redirectionMarginal (dN n : ℝ) 1) atTop (𝓝 (2/9)) := by
  have hlow : Tendsto (fun n => 2/9 - 1 / (dN n : ℝ)) atTop (𝓝 (2/9)) := by
    simpa using (tendsto_const_nhds (x := (2/9 : ℝ))).sub tendsto_inv_dN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    (fun n => ?_)
  · exact (marginal_bracket _ (by rw [dN_real]; have := Nat.cast_nonneg (α := ℝ) n; linarith)).1
  · exact (marginal_bracket _ (by rw [dN_real]; have := Nat.cast_nonneg (α := ℝ) n; linarith)).2

/-- **P8, intensity limit.** `Λ_d(w) → (2/9)·2212` along the odd banks. -/
theorem witness_intensity_tendsto : Tendsto (fun n => intensityR n) atTop (𝓝 ((2/9) * 2212)) := by
  exact (tendsto_marginal.mul_const (2212 : ℝ)).congr fun n => (intensityR_eq n).symm

theorem tendsto_bankLoss : Tendsto (fun n => 1 - 512 / (dN n : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_dN.const_mul 512)
  simp only [mul_zero, sub_zero] at h
  refine h.congr fun n => ?_
  rw [mul_one_div]

/-- **P8, bank factor limit.** On the witness, `J_2^{R_1}(w) / J_2^{V_1}(w) → 1`. -/
theorem witness_bank_factor_tendsto : Tendsto (fun n => (coeffR n) / (9657592 / 81 : ℝ)) atTop (𝓝 1) := by
  have hV : (0 : ℝ) < 9657592 / 81 := by norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_bankLoss tendsto_const_nhds
    (fun n => ?_) (fun n => ?_)
  · rw [le_div_iff₀ hV]; exact coeffR_ge n
  · rw [div_le_one hV]; exact coeffR_le n

/-- **P8, normalized limit.** `2 J_2^{R_1}(w)/Λ_d(w)² → 1 - (58/553)/8` along the odd banks: the
marked law reaches the auxiliary degree-two value in the limit. -/
theorem witness_normalized_tendsto :
    Tendsto (fun n => 2 * (coeffR n) / (intensityR n) ^ 2) atTop (𝓝 (1 - (58/553)/8)) := by
  have hLpos : ∀ n, 0 < (intensityR n) := fun n => by
    rw [intensityR_eq]
    have := (marginal_le (dN n : ℝ) (by rw [dN_real]; have := Nat.cast_nonneg (α := ℝ) n; linarith)).1
    positivity
  have hsq : Tendsto (fun n => (intensityR n) ^ 2) atTop (𝓝 (((2/9) * 2212) ^ 2)) :=
    witness_intensity_tendsto.pow 2
  have hne : ((2/9 : ℝ) * 2212) ^ 2 ≠ 0 := by norm_num
  have hval : 2 * (9657592 / 81 : ℝ) / ((2/9 : ℝ) * 2212) ^ 2 = 1 - (58/553)/8 := by norm_num
  have hup : Tendsto (fun n => 2 * (9657592 / 81 : ℝ) / (intensityR n) ^ 2) atTop (𝓝 (1 - (58/553)/8)) := by
    rw [← hval]; exact tendsto_const_nhds.div hsq hne
  have hlo : Tendsto (fun n => (1 - 512 / (dN n : ℝ)) * (2 * (9657592 / 81 : ℝ)) / (intensityR n) ^ 2) atTop
      (𝓝 (1 - (58/553)/8)) := by
    rw [← hval, show 2 * (9657592 / 81 : ℝ) / ((2/9 : ℝ) * 2212) ^ 2 =
      1 * (2 * (9657592 / 81 : ℝ)) / ((2/9 : ℝ) * 2212) ^ 2 by ring]
    exact (tendsto_bankLoss.mul_const _).div hsq hne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun n => ?_) (fun n => ?_)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith [coeffR_ge n]
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith [coeffR_le n]

end PoissonReserve.Paper1.WitnessP8
