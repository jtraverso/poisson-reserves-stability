module

public import PoissonReserve.Paper1.WitnessP8Aux
public import PoissonReserve.MarkedRepairComparison
public import PoissonReserve.MarkedRedirectionMarginal
public import PoissonReserve.Paper1.Marked

/-!
# P8: the bank limit of the degree-two witness (R028 §3, last paragraph)

For a fixed physical network the bank may contain arbitrarily many extra vertices.  In the
marked redirection law `R_h` a compatible inclusion is the auxiliary inclusion times the
probability of a bank-avoidance event; this probability tends to one as `d → ∞`.

* `markedRedirectionInclusion_ge` (all networks, all compatible `S`, all `h ≥ 0`):
  `(1 - |S| 2^s/(|V|-1)) · q^{V_h}(S) ≤ q^{R_h}(S)`.  The bank tilt is at most `2^s` and a
  single partner event has uniform mass `1/(|V|-1)` (union bound).
* `marked_degree_two_bank_limit`: on the eight-block witness with bank size `d+1`,
  `2 J_2^{R_1}(w) ≥ (1 - 512/d)(1 - (58/553)/8) Λ_∞(w)²` while `Λ_d(w) ≤ Λ_∞(w)`.
* `redirectionReserve_le_ceiling`: if the redirection law has reserve `g/s` on all networks with
  `s = 8` blocks, then `g ≤ 58/553`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.WitnessP8
open R019 R018

/-! ## Gate average without gates -/

section Gate
variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- With survival `1` and no gate amplitude the repair average is the auxiliary inclusion. -/
theorem repairGateAverage_one_zero (net : RedirectionIncidence E B) (h : ℝ) :
    repairGateAverage net 1 0 h = redirectionInclusion net h Finset.univ := by
  classical
  unfold repairGateAverage
  rw [redirectionInclusion_disintegrate]
  apply Finset.sum_congr rfl
  intro u _
  rw [conditional_redirection_inclusion]
  congr 1
  by_cases hu : realizesSupport net u
  · have hr : ∀ e ∈ (Finset.univ : Finset E), sourceRealizes net u e := fun e _ => hu e
    rw [if_pos hu, if_pos hr]
    have hconst : (fun g => ∏ e, repairGateFactor net u 1 0 h e g) =
        fun _ => ∏ e, rowMultiplier net u h e := by
      funext g
      apply Finset.prod_congr rfl
      intro e _
      rw [repairRowAmplitude_rowMultiplier]
      unfold repairGateFactor
      ring
    rw [hconst, gateExpectation_const, Finset.card_univ]
  · rw [if_neg hu, if_neg (fun hr => hu (fun e => hr e (Finset.mem_univ e)))]

end Gate

/-! ## Bank avoidance from below -/

section Bank
variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R] in
theorem completionKappa_le_two (D : OwnedColumnData B V) (i : B) (σ : BankState V) :
    completionKappa D i σ ≤ 2 := by
  classical
  unfold completionKappa
  split_ifs <;> norm_num

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R] in
/-- The completion tilt of the marked bank is at most `2^s`. -/
theorem markedBankWeight_le (D : OwnedColumnData B V) (σ : BankState V) :
    markedBankWeight D Finset.univ σ ≤ 2 ^ Fintype.card B * uniformBankWeight σ := by
  unfold markedBankWeight completionDensity
  have hk : ∏ i ∈ (Finset.univ : Finset B), completionKappa D i σ ≤
      ∏ _i ∈ (Finset.univ : Finset B), (2 : ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => completionKappa_nonneg D i σ)
      (fun i _ => completionKappa_le_two D i σ)
  rw [Finset.prod_const, Finset.card_univ] at hk
  have hu : 0 ≤ uniformBankWeight σ := inv_nonneg.mpr (Nat.cast_nonneg _)
  nlinarith

omit [Fintype R] [DecidableEq B] in
/-- Without triggers, the marked bank avoids all ordinary requirements with probability at
least `1 - |S| 2^s / (|V| - 1)`. -/
theorem requirementEvent_ge [Nonempty (BankState V)] [DecidableEq B]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) (hT : physicalTriggerSet net θ S = ∅)
    (hV : 2 ≤ Fintype.card V) :
    1 - (S.card : ℝ) * 2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1) ≤
      markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ
        (physicalRequirementEvent net emb θ S hS hu) := by
  classical
  set D := markedOwnedColumnData net emb θ
  set ends := physicalRequirementEndpoints net emb θ S hS hu
  set O := physicalOrdinarySet net θ S
  set A := physicalRequirementEvent net emb θ S hS hu
  have hV1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith
  -- total mass
  have htot : ∑ σ, markedBankWeight D Finset.univ σ = 1 :=
    (markedBankWeight_probability D Finset.univ).2
  have hsplit : ∑ σ, markedBankWeight D Finset.univ σ =
      markedBankEventMass D Finset.univ A +
        ∑ σ, (if A σ then 0 else markedBankWeight D Finset.univ σ) := by
    unfold markedBankEventMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro σ _
    split_ifs <;> ring
  -- the complement is covered by single partner events
  have hcover : ∀ σ, (if A σ then 0 else markedBankWeight D Finset.univ σ) ≤
      ∑ e ∈ O, (if bankPartner σ (ends (e, false)) = ends (e, true) then
        2 ^ Fintype.card B * uniformBankWeight σ else 0) := by
    intro σ
    by_cases hA : A σ
    · rw [if_pos hA]
      exact Finset.sum_nonneg fun e _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (inv_nonneg.mpr (Nat.cast_nonneg _))
        · exact le_rfl
    · rw [if_neg hA]
      have hex : ∃ e ∈ O, bankPartner σ (ends (e, false)) = ends (e, true) := by
        by_contra hno
        push Not at hno
        apply hA
        refine ⟨?_, hno⟩
        rw [hT]
        exact bankMatches_empty ends σ
      obtain ⟨e, he, hhit⟩ := hex
      calc markedBankWeight D Finset.univ σ ≤ 2 ^ Fintype.card B * uniformBankWeight σ :=
            markedBankWeight_le D σ
        _ = (if bankPartner σ (ends (e, false)) = ends (e, true) then
              2 ^ Fintype.card B * uniformBankWeight σ else 0) := by rw [if_pos hhit]
        _ ≤ _ := Finset.single_le_sum (f := fun e => (if bankPartner σ (ends (e, false)) =
              ends (e, true) then 2 ^ Fintype.card B * uniformBankWeight σ else 0))
            (fun e _ => by
              split_ifs
              · exact mul_nonneg (by positivity) (inv_nonneg.mpr (Nat.cast_nonneg _))
              · exact le_rfl) he
  -- each single partner event has uniform mass `1/(|V|-1)`
  have hsingle : ∀ e ∈ O, ∑ σ, (if bankPartner σ (ends (e, false)) = ends (e, true) then
      2 ^ Fintype.card B * uniformBankWeight σ else 0) =
        2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1) := by
    intro e _
    have hb := concrete_uniformBank_inclusions ends {e}
    have hm : bankMass (bankMatches ends {e}) =
        bankMass (fun σ => bankPartner σ (ends (e, false)) = ends (e, true)) :=
      bankMass_congr (fun σ => by simp [bankMatches])
    rw [hm] at hb
    simp only [Finset.card_singleton, bankDenominator, Finset.prod_range_one,
      Nat.cast_zero, mul_zero, sub_zero] at hb
    unfold bankMass at hb
    rw [div_eq_mul_one_div, ← hb, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    split_ifs <;> simp
  have hbound : ∑ σ, (if A σ then 0 else markedBankWeight D Finset.univ σ) ≤
      (O.card : ℝ) * (2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1)) := by
    calc _ ≤ ∑ σ, ∑ e ∈ O, (if bankPartner σ (ends (e, false)) = ends (e, true) then
            2 ^ Fintype.card B * uniformBankWeight σ else 0) := Finset.sum_le_sum fun σ _ => hcover σ
      _ = ∑ e ∈ O, ∑ σ, (if bankPartner σ (ends (e, false)) = ends (e, true) then
            2 ^ Fintype.card B * uniformBankWeight σ else 0) := Finset.sum_comm
      _ = _ := by rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul]
  have hO : (O.card : ℝ) ≤ S.card := by
    have h1 : O.card ≤ (Finset.univ : Finset S).card := Finset.card_le_univ O
    rw [Finset.card_univ, Fintype.card_coe] at h1
    exact_mod_cast h1
  have hc : (O.card : ℝ) * (2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1)) ≤
      (S.card : ℝ) * 2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hO (by positivity)
  linarith

/-- **Bank limit, inclusion form.** For every network, bank, compatible set and `h ≥ 0`,
the marked redirection inclusion is at least `(1 - |S| 2^s/(|V|-1))` times the auxiliary one. -/
theorem markedRedirectionInclusion_ge [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (h : ℝ) (h0 : 0 ≤ h) (hV : 2 ≤ Fintype.card V) :
    (1 - (S.card : ℝ) * 2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1)) *
      inclusionMass (physicalWeight net.toPhysicalIncidence h) (physicalOutput net.toPhysicalIncidence) S
      ≤ markedRedirectionInclusion net emb h S := by
  classical
  set c := (S.card : ℝ) * 2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1)
  have hphys := physical_repair_auxiliary_average net S hS 1 h
  rw [sub_self, repairGateAverage_one_zero, physicalInclusion_restrict_univ] at hphys
  rw [← hphys, markedRedirectionInclusion_disintegrate]
  unfold physicalRepairMajorantAverage
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro θ _
  have haux : 0 ≤ markedAuxiliaryWeight θ := markedAuxiliaryWeight_probability.1 θ
  by_cases hu : ∀ e ∈ S, physicalCanonical net θ.1 e
  · rw [if_pos hu, redirectionMarginalConditional_bank_factor net emb θ h S hS hu]
    set P := ∏ e ∈ S, physicalRepairMajorant net θ 1 h e
    have hP : 0 ≤ P := Finset.prod_nonneg fun e _ =>
      physicalRepairMajorant_nonneg net θ 1 h e (by norm_num) h0
    by_cases hz : P = 0
    · rw [hz]; simp
    · have hT : physicalTriggerSet net θ S = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro e _ ht
        apply hz
        exact Finset.prod_eq_zero e.property
          (by simp [physicalRepairMajorant, ht, repairRequirementMajorant])
      have hm := requirementEvent_ge net emb θ S hS hu hT hV
      calc (1 - c) * (markedAuxiliaryWeight θ * P) =
            markedAuxiliaryWeight θ * (P * (1 - c)) := by ring
        _ ≤ markedAuxiliaryWeight θ * (P * markedBankEventMass (markedOwnedColumnData net emb θ)
              Finset.univ (physicalRequirementEvent net emb θ S hS hu)) := by
          apply mul_le_mul_of_nonneg_left _ haux
          exact mul_le_mul_of_nonneg_left hm hP
  · rw [if_neg hu]
    have hex : ∃ e ∈ S, ¬physicalCanonical net θ.1 e := by
      push Not at hu; exact hu
    obtain ⟨e, he, hue⟩ := hex
    have h0' : ∑ σ : BankState V, markedBankWeight (markedOwnedColumnData net emb θ) Finset.univ σ *
        redirectionMarginalConditional net emb θ σ h S = 0 := by
      apply Finset.sum_eq_zero; intro σ _
      rw [redirectionMarginalConditional_unrealized net emb θ σ h S e he hue, mul_zero]
    rw [h0']; simp

/-- Coefficient form: `(1 - |j| 2^s/(|V|-1)) J_j^{V_h} ≤ J_j^{R_h}` for nonnegative loads. -/
theorem markedRedirection_coeff_ge [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (h : ℝ) (h0 : 0 ≤ h) (hV : 2 ≤ Fintype.card V) (j : ℕ)
    (hc : (j : ℝ) * 2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1) < 1)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (1 - (j : ℝ) * 2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1)) *
      (generatingPolynomial (physicalWeight net.toPhysicalIncidence h)
        (physicalOutput net.toPhysicalIncidence) w).coeff j ≤
      (generatingPolynomial (markedRedirectionWeight net emb h)
        (markedRedirectionPathOutput net emb) w).coeff j := by
  set c := (j : ℝ) * 2 ^ Fintype.card B / ((Fintype.card V : ℝ) - 1)
  have hpos : 0 < 1 - c := by linarith
  have hcmp := generatingCoefficient_compare_on_compatible (physicalCompatible net.toPhysicalIncidence)
    (physicalWeight net.toPhysicalIncidence h) (physicalOutput net.toPhysicalIncidence)
    (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb)
    (physical_lawCompatible net.toPhysicalIncidence h) (markedRedirection_lawCompatible net emb h)
    w hw j (1 - c)⁻¹ (by
      intro A hA hcard
      have hge := markedRedirectionInclusion_ge net emb A hA h h0 hV
      rw [hcard] at hge
      unfold markedRedirectionInclusion at hge
      rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
      exact hge)
  rw [inv_mul_eq_div, le_div_iff₀ hpos] at hcmp
  linarith

end Bank

/-! ## The witness with a growing bank -/

theorem card_bank (d : ℕ) : Fintype.card (Fin (d+1)) = d + 1 := Fintype.card_fin _

theorem marginal_le (d : ℝ) (hd : 5 ≤ d) :
    0 < R016.redirectionMarginal d 1 ∧ R016.redirectionMarginal d 1 ≤ 2/9 := by
  have hg := R016.gain_lower_bound d hd
  have hg1 : R016.gainFactor d ≤ 1 := by
    unfold R016.gainFactor
    have h1 : 0 ≤ 1/d := by positivity
    have h2 : 0 ≤ 3/(8*d*(d-2)) := by
      apply div_nonneg (by norm_num)
      apply mul_nonneg (by positivity) (by linarith)
    linarith
  have h24 : 0 ≤ 1/(24*d) := by positivity
  have h24' : 1/(24*d) ≤ 1/120 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold R016.redirectionMarginal
  constructor <;> nlinarith

theorem witness_intensity (d : ℕ) (hd : 31 ≤ d) [Nonempty (BankState (Fin (d+1)))] :
    lawIntensity (markedRedirectionWeight wNet (wEmb d hd) 1)
      (markedRedirectionPathOutput wNet (wEmb d hd)) wLoad =
        R016.redirectionMarginal (d : ℝ) 1 * 2212 := by
  unfold lawIntensity
  simp only [markedRedirection_marginal_exact, card_bank]
  rw [← Finset.mul_sum, sum_wLoad]
  push_cast; ring_nf

/-- **P8, bank limit.** On the eight-block witness, at `h = 1` and bank `d+1` (`d > 512`, odd),
`2 J_2^{R_1}(w) ≥ (1 - 512/d)(1 - (58/553)/8) Λ_∞(w)²` with `Λ_∞(w) = (2/9)·2212`, while the
actual intensity satisfies `Λ_d(w) ≤ Λ_∞(w)`.  Hence the normalized degree-two coefficient of
`R_1` tends to the auxiliary value `1 - (58/553)/8` from below the reserve threshold. -/
theorem marked_degree_two_bank_limit (d : ℕ) (hd : 31 ≤ d) (hd512 : 512 < d) (hodd : d % 2 = 1) :
    haveI := bankState_nonempty d hodd
    (1 - 512 / (d : ℝ)) * (1 - (58/553) / 8) * ((2/9) * 2212) ^ 2 ≤
      2 * (generatingPolynomial (markedRedirectionWeight wNet (wEmb d hd) 1)
        (markedRedirectionPathOutput wNet (wEmb d hd)) wLoad).coeff 2 ∧
    lawIntensity (markedRedirectionWeight wNet (wEmb d hd) 1)
      (markedRedirectionPathOutput wNet (wEmb d hd)) wLoad ≤ (2/9) * 2212 := by
  haveI := bankState_nonempty d hodd
  have hd' : (31 : ℝ) ≤ d := by exact_mod_cast hd
  have hd5 : (512 : ℝ) < d := by exact_mod_cast hd512
  have hV : 2 ≤ Fintype.card (Fin (d+1)) := by rw [card_bank]; omega
  have hcV : ((Fintype.card (Fin (d+1)) : ℕ) : ℝ) - 1 = d := by rw [card_bank]; push_cast; ring
  have hc : ((2 : ℕ) : ℝ) * 2 ^ Fintype.card WB / ((Fintype.card (Fin (d+1)) : ℝ) - 1) = 512 / d := by
    rw [hcV]; simp; norm_num
  have hlt : ((2 : ℕ) : ℝ) * 2 ^ Fintype.card WB / ((Fintype.card (Fin (d+1)) : ℝ) - 1) < 1 := by
    rw [hc, div_lt_one (by linarith)]; linarith
  have hge := markedRedirection_coeff_ge wNet (wEmb d hd) 1 (by norm_num) hV 2 hlt wLoad wLoad_nonneg
  rw [hc, aux_coeff_two] at hge
  refine ⟨by linarith, ?_⟩
  rw [witness_intensity]
  have hm := marginal_le (d : ℝ) (by linarith)
  nlinarith

/-- **P8, ceiling.** If the marked redirection law has the factorial reserve `g/s` on every
network, bank, and time, for the bank sizes in `I ∋ 8`, then `g ≤ 58/553`. -/
theorem redirectionReserve_le_ceiling (g : ℝ) (I : Set ℕ) (h8 : 8 ∈ I)
    (hR : RedirectionReserve.{0} g I) : g ≤ 58/553 := by
  by_contra hg
  push Not at hg
  set δ := g/8 - 29/2212 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (512/δ + 512)
  set d := 2*N + 1 with hdN
  have hN512 : 512 < N := by
    have : (512 : ℝ) < N := by have := div_pos (by norm_num : (0:ℝ) < 512) hδpos; linarith
    exact_mod_cast this
  have hd31 : 31 ≤ d := by omega
  have hd512 : 512 < d := by omega
  have hodd : d % 2 = 1 := by omega
  haveI := bankState_nonempty d hodd
  have hdR : (512 : ℝ)/δ < d := by
    have : (N : ℝ) ≤ d := by rw [hdN]; push_cast; linarith
    linarith
  have hF := hR WE WB WR (Fin (d+1)) wNet (wEmb d hd31) d (card_bank d) (by omega) hodd
    (by simp) (by simpa using h8) 1 (by norm_num) le_rfl
  have hp := hF.profile wLoad wLoad_nonneg 2 (by simp)
  obtain ⟨hlow, -⟩ := marked_degree_two_bank_limit d hd31 hd512 hodd
  rw [witness_intensity, degreeProfile_two] at hp
  have hm := marginal_le (d : ℝ) (by
    have : (31 : ℝ) ≤ d := by exact_mod_cast hd31
    linarith)
  simp only [Fintype.card_fin] at hp
  norm_num at hp hlow
  -- `512/d < δ`
  have hd0 : (0 : ℝ) < d := by positivity
  have hcd : 512 / (d : ℝ) < δ := by
    rw [div_lt_iff₀ hd0]
    rw [div_lt_iff₀ hδpos] at hdR
    linarith
  set m := R016.redirectionMarginal (d : ℝ) 1
  have ht0 : 0 < 512 / (d : ℝ) := by positivity
  have ht1 : 512 / (d : ℝ) < 1 := by
    rw [div_lt_one hd0]; exact_mod_cast hd512
  by_cases hsign : 1 - g/8 ≤ 0
  · have hneg : (m * 2212) ^ 2 / 2 * (1 - g/8) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign
    have hpos : 0 < (1 - 512 / (d : ℝ)) * (2183 / 2212) * (19571776 / 81) := by
      have : 0 < 1 - 512 / (d : ℝ) := by linarith
      positivity
    linarith
  · push Not at hsign
    have hup : (m * 2212) ^ 2 / 2 * (1 - g/8) ≤ ((2/9) * 2212) ^ 2 / 2 * (1 - g/8) := by
      apply mul_le_mul_of_nonneg_right _ hsign.le
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact pow_le_pow_left₀ (by linarith [hm.1]) (by linarith [hm.2]) 2
    linarith

end PoissonReserve.Paper1.WitnessP8
