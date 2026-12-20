module

public import PoissonReserve.Paper1.CreditContraction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# P3: the adaptive credit step (base 09172, curvature of 09175)

* `capacity_factor_curved`: for `1 < C ≤ K`,
  `1 - 1/C ≤ (1 - 1/K) exp(-[(K-C)/(K(K-1)) + (K-C)²/K³])`; this is the exact logarithmic
  derivative together with the curvature term of the 09175 closure.
* `CreditStateC`, `credit_stepC`, `credit_contractionC`: the credit contraction of R033 with this
  larger gain.
* `adaptive_state`: the adaptive reserve of the 09172 closure. With `D = β_{a+1}/(n-a)`,
  `κ = K_a - τ p`, `ε = f D (κ - 1)`, `2 f (1 + w̄ U) ≤ 1`, `D s ≤ U`, `f U M ≤ E ≤ 1` and the reserve
  `B s - w_p p`, the shifted capacity `C = κ - (2ε - ε²)(B s - w_p p)` satisfies the payment, and
  `K_a - C ≥ c p + q` with `c = τ - (2-E) f U (τ w̄ + w_p M)` and `q = (2-E) f D (K_a - 1) B s`.
* `adaptive_spend`: the reader's increments (`H ≤ F/M`, curvature `F²(k-v)² B_min L_D/M³`)
  satisfy the spending inequality.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

/-- Exact logarithmic derivative plus curvature: the gain of a capacity drop `K → C`. -/
def curvedGain (K C : ℝ) : ℝ := (K - C) / (K * (K - 1)) + (K - C) ^ 2 / K ^ 3

theorem curvedGain_diff {K C : ℝ} (hC : 1 < C) (hCK : C ≤ K) :
    2 * (K - C) / ((K - C) + 2 * K * (C - 1)) - curvedGain K C =
      (K - C) ^ 2 * (K * (3 * K - 2) + (K - C) * (K - 1) * (2 * K - 1)) /
        (K ^ 3 * (K - 1) * ((K - C) + 2 * K * (C - 1))) := by
  have hK : 1 < K := lt_of_lt_of_le hC hCK
  have h1 : K - 1 ≠ 0 := by linarith
  have h2 : K ≠ 0 := by linarith
  have h3 : (K - C) + 2 * K * (C - 1) ≠ 0 := by nlinarith
  unfold curvedGain
  field_simp
  ring

/-- **Curved capacity factor** (09175, «Curvatura de la pérdida logarítmica»). -/
theorem capacity_factor_curved {C K : ℝ} (hC : 1 < C) (hCK : C ≤ K) :
    1 - 1 / C ≤ (1 - 1 / K) * Real.exp (-curvedGain K C) := by
  have hK : 1 < K := lt_of_lt_of_le hC hCK
  have hC1 : 0 < C - 1 := by linarith
  have hK1 : 0 < K - 1 := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 ≤ K - C := by linarith
  have hden : 0 < (K - C) + 2 * K * (C - 1) := by nlinarith
  set y := (K - C) / (K * (C - 1)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hlog := Real.le_log_one_add_of_nonneg hy0
  have hyform : 2 * y / (y + 2) = 2 * (K - C) / ((K - C) + 2 * K * (C - 1)) := by
    rw [hy]; field_simp
  have hg : curvedGain K C ≤ 2 * y / (y + 2) := by
    rw [hyform]
    have hd := curvedGain_diff hC hCK
    have : 0 ≤ (K - C) ^ 2 * (K * (3 * K - 2) + (K - C) * (K - 1) * (2 * K - 1)) /
        (K ^ 3 * (K - 1) * ((K - C) + 2 * K * (C - 1))) := by
      apply div_nonneg
      · apply mul_nonneg (sq_nonneg _)
        have : 0 ≤ (K - C) * (K - 1) * (2 * K - 1) := by
          apply mul_nonneg (mul_nonneg hd0 hK1.le); linarith
        nlinarith
      · positivity
    linarith
  have h1y : 0 < 1 + y := by linarith
  have hexp : Real.exp (curvedGain K C) ≤ 1 + y := by
    calc Real.exp (curvedGain K C) ≤ Real.exp (Real.log (1 + y)) :=
          Real.exp_le_exp.2 (hg.trans hlog)
      _ = 1 + y := Real.exp_log h1y
  have hid : (1 - 1 / K) * (1 + y)⁻¹ = 1 - 1 / C := by
    rw [hy]; field_simp; ring
  rw [← hid, Real.exp_neg]
  apply mul_le_mul_of_nonneg_left _ (by
    have := (div_le_one hK0).2 hK.le; linarith)
  exact inv_anti₀ (Real.exp_pos _) hexp

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The credit state with the curved gain. -/
structure CreditStateC (q : Finset E → ℝ) (P : Finset E) (K β α : ℕ → ℝ) (j : ℕ)
    (A : Finset E) : Prop where
  K_gt : 1 < K A.card
  beta_nonneg : 0 ≤ β (A.card + 1)
  pay : ∃ (κ C ε : ℝ) (v : E → ℝ), 0 < κ ∧ Capacity q A κ ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ (∀ e, 0 ≤ v e) ∧
    (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * v f) ≤ privInd P e) ∧
    1 < C ∧ C ≤ K A.card ∧ κ - (2 * ε - ε ^ 2) * (∑ e ∈ Aᶜ, v e) ≤ C ∧
    2 * ε * ((j - 1 - A.card : ℕ) : ℝ) ≤ (C - 1) * β (A.card + 1) ∧
    (β A.card - β (A.card + 1)) * ((A ∩ P).card : ℝ) + (α A.card - α (A.card + 1)) ≤
      ((j - 1 - A.card : ℕ) : ℝ) * curvedGain (K A.card) C

theorem credit_stepC (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (P : Finset E) (K β α : ℕ → ℝ) (j : ℕ)
    (hK : ∀ a, a + 2 ≤ j → 1 ≤ K a)
    (hstate : ∀ A : Finset E, A.card + 2 ≤ j → CreditStateC q P K β α j A) :
    ContractionStep q j fun A => uniformProduct K j A.card *
      Real.exp (-(β A.card * ((A ∩ P).card : ℝ) + α A.card)) := by
  intro A n hn hA y hy h1
  have hA2 : A.card + 2 ≤ j := by omega
  have hnj : j - 1 - A.card = n := by omega
  obtain ⟨hKa, hβ, κ, C, ε, v, hκ, hcap, hε0, hε1, hv, hMv, hC, hCK, hshift, hpay, hspend⟩ :=
    hstate A hA2
  rw [hnj] at hpay hspend
  set a := A.card with ha
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : ∀ e, 0 ≤ privInd P e := fun e => by unfold privInd; split_ifs <;> norm_num
  have hb1 : ∀ e, privInd P e ≤ 1 := fun e => by unfold privInd; split_ifs <;> norm_num
  obtain ⟨e, he, hye, hc⟩ := exists_weighted_child hκ hcap (fun e => ε * v e)
    (fun e => ε * privInd P e) (fun e => Real.exp (β (a + 1) * privInd P e / n) - 1)
    (fun e => mul_nonneg hε0 (hv e))
    (fun e => (mul_le_of_le_one_right hε0 (hb1 e)).trans hε1)
    (fun e he => by
      have := mul_le_mul_of_nonneg_left (hMv e he) hε0
      refine le_trans (le_of_eq ?_) this
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring)
    hC
    (by
      refine le_trans ?_ hshift
      have h2 : (∑ e ∈ Aᶜ, ε * v e * (ε * privInd P e)) ≤ ε ^ 2 * ∑ e ∈ Aᶜ, v e := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        have := mul_le_mul_of_nonneg_left (hb1 e) (mul_nonneg (sq_nonneg ε) (hv e))
        linarith
      rw [← Finset.mul_sum]
      linarith)
    (fun e _ => by
      have h3 := Real.add_one_le_exp (β (a + 1) * privInd P e / n)
      have h4 : 2 * (ε * privInd P e) ≤ (C - 1) * (β (a + 1) * privInd P e / n) := by
        have h5 := mul_le_mul_of_nonneg_right hpay (hb0 e)
        rw [mul_div_assoc', le_div_iff₀ hn0]
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
    y hy h1
  refine ⟨e, he, hye, ?_⟩
  have heA := Finset.mem_compl.1 he
  have hcard : (insert e A).card = a + 1 := Finset.card_insert_of_notMem heA
  have hp : (((insert e A) ∩ P).card : ℝ) = ((A ∩ P).card : ℝ) + privInd P e := by
    unfold privInd
    by_cases hP : e ∈ P
    · rw [Finset.insert_inter_of_mem hP, Finset.card_insert_of_notMem
        fun h => heA (Finset.mem_inter.1 h).1]
      simp [hP]
    · rw [Finset.insert_inter_of_notMem hP]; simp [hP]
  have hU : 0 ≤ uniformProduct K j (a + 1) := Finset.prod_nonneg fun i hi => by
    have hi' := (Finset.mem_Ico.1 hi).2
    have h1 := hK i (by omega)
    have := (div_le_one (by linarith : (0 : ℝ) < K i)).2 h1
    exact pow_nonneg (by linarith) _
  have hrec : uniformProduct K j a = (1 - 1 / K a) ^ n * uniformProduct K j (a + 1) := by
    unfold uniformProduct
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), hnj]
  simp only [hcard, hp]
  set pA := ((A ∩ P).card : ℝ) with hpA
  have hKf : 0 ≤ 1 - 1 / K a := by
    have := (div_le_one (by linarith : (0 : ℝ) < K a)).2 hKa.le; linarith
  have h6 : childLoad q A y e ≤ (1 - 1 / K a) * Real.exp (-curvedGain (K a) C) *
      Real.exp (β (a + 1) * privInd P e / n) := by
    refine hc.trans ?_
    rw [add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (capacity_factor_curved hC hCK) (Real.exp_pos _).le
  have h7 := pow_le_pow_left₀ (childLoad_nonneg q hq A y hy e) h6 n
  have h8 : ((1 - 1 / K a) * Real.exp (-curvedGain (K a) C) *
      Real.exp (β (a + 1) * privInd P e / n)) ^ n =
      (1 - 1 / K a) ^ n * Real.exp (β (a + 1) * privInd P e - n * curvedGain (K a) C) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [h8] at h7
  calc uniformProduct K j (a + 1) *
        Real.exp (-(β (a + 1) * (pA + privInd P e) + α (a + 1))) * childLoad q A y e ^ n
      ≤ uniformProduct K j (a + 1) *
          Real.exp (-(β (a + 1) * (pA + privInd P e) + α (a + 1))) *
          ((1 - 1 / K a) ^ n *
            Real.exp (β (a + 1) * privInd P e - n * curvedGain (K a) C)) :=
        mul_le_mul_of_nonneg_left h7 (mul_nonneg hU (Real.exp_pos _).le)
    _ = uniformProduct K j a * Real.exp (-(β (a + 1) * (pA + privInd P e) + α (a + 1)) +
          (β (a + 1) * privInd P e - n * curvedGain (K a) C)) := by
        rw [hrec, Real.exp_add]; ring
    _ ≤ uniformProduct K j a * Real.exp (-(β a * pA + α a)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_
        · linarith
        · rw [hrec]; exact mul_nonneg (pow_nonneg hKf n) hU

/-- **Credit contraction.** A recipe valid at every state gains `exp(-α_0)` at the root. -/
theorem credit_contractionC (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (hq0 : q ∅ = 1) (P : Finset E)
    (K β α : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j) (hβ : β (j - 1) = 0) (hα : α (j - 1) = 0)
    (hstate : ∀ A : Finset E, A.card + 2 ≤ j → CreditStateC q P K β α j A)
    (hK : ∀ a, a + 2 ≤ j → 1 ≤ K a) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (j.factorial : ℝ) * arrayCoefficient q b j ≤
      (∑ e, b e * q {e}) ^ j * (uniformProduct K j 0 * Real.exp (-α 0)) := by
  have h := contraction_coefficient q hq hq0 j hj _
    (fun A hA => by
      have hA' : A.card = j - 1 := by omega
      simp only [hA', hβ, hα]
      simp [uniformProduct])
    (credit_stepC q hq P K β α j hK hstate) b hb
  simpa using h


/-- The curved gain is monotone in the capacity drop. -/
theorem curvedGain_ge {K C c q p : ℝ} (hK : 1 < K) (hc : 0 ≤ c) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hX : c * p + q ≤ K - C) :
    (c * p + q) / (K * (K - 1)) + (q ^ 2 + 2 * (c * p) * q) / K ^ 3 ≤ curvedGain K C := by
  unfold curvedGain
  have hK0 : 0 < K := by linarith
  have hK1 : 0 < K - 1 := by linarith
  have hcp : 0 ≤ c * p := mul_nonneg hc hp
  apply add_le_add
  · exact div_le_div_of_nonneg_right hX (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have h0 : 0 ≤ c * p + q := by linarith
    nlinarith [mul_le_mul hX hX h0 (h0.trans hX)]

/-- **The adaptive reserve step** (09172, «Reserva adaptativa en los registros ponderados»). -/
theorem adaptive_state (q : Finset E → ℝ) (P : Finset E) (K β α : ℕ → ℝ) (j : ℕ)
    (A : Finset E) (hA : A.card + 2 ≤ j)
    (s τ wb U f Eb M B wp c qv : ℝ)
    (hs : 0 < s) (hf0 : 0 ≤ f) (hf : 2 * f * (1 + wb * U) ≤ 1)
    (hU0 : 0 ≤ U) (hwb : 0 ≤ wb) (hEf : f * U * M ≤ Eb) (hE1 : Eb ≤ 1)
    (hτ : 0 ≤ τ) (hwp : 0 ≤ wp) (hB : 0 ≤ B) (hBw : B ≤ wb)
    (hKM : K A.card ≤ s * M)
    (hκ1 : 1 < K A.card - τ * (A ∩ P).card)
    (hW0 : 0 ≤ B * s - wp * (A ∩ P).card)
    (hcap : Capacity q A (K A.card - τ * (A ∩ P).card))
    (hres : ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * v f) ≤ privInd P e) ∧
      B * s - wp * (A ∩ P).card ≤ ∑ e ∈ Aᶜ, v e)
    (hβ0 : 0 ≤ β (A.card + 1))
    (hD : β (A.card + 1) * s ≤ U * ((j - 1 - A.card : ℕ) : ℝ))
    (hcdef : c = τ - (2 - Eb) * f * U * (τ * wb + wp * M)) (hc : 0 ≤ c)
    (hqdef : qv = (2 - Eb) * f * (β (A.card + 1) / ((j - 1 - A.card : ℕ) : ℝ)) *
      (K A.card - 1) * B * s)
    (hspend : (β A.card - β (A.card + 1)) * ((A ∩ P).card : ℝ) + (α A.card - α (A.card + 1)) ≤
      ((j - 1 - A.card : ℕ) : ℝ) * ((c * (A ∩ P).card + qv) / (K A.card * (K A.card - 1)) +
        (qv ^ 2 + 2 * (c * (A ∩ P).card) * qv) / K A.card ^ 3)) :
    CreditStateC q P K β α j A := by
  obtain ⟨v, hv0, hvf, hvR⟩ := hres
  have hn : (0 : ℝ) < ((j - 1 - A.card : ℕ) : ℝ) := by
    have : 0 < j - 1 - A.card := by omega
    exact_mod_cast this
  set n : ℝ := ((j - 1 - A.card : ℕ) : ℝ) with hndef
  set p : ℝ := ((A ∩ P).card : ℝ) with hpdef
  set Ka : ℝ := K A.card with hKa
  set β1 : ℝ := β (A.card + 1) with hβ1
  have hp0 : 0 ≤ p := by positivity
  have hτp : 0 ≤ τ * p := mul_nonneg hτ hp0
  have hK1 : 1 < Ka := by linarith
  set D : ℝ := β1 / n with hDdef
  have hD0 : 0 ≤ D := div_nonneg hβ0 hn.le
  have hDn : D * n = β1 := by rw [hDdef]; field_simp
  have hDs : D * s ≤ U := by
    rw [hDdef, div_mul_eq_mul_div, div_le_iff₀ hn]; linarith
  set κ : ℝ := Ka - τ * p with hκ
  set W : ℝ := B * s - wp * p with hW
  set ε : ℝ := f * D * (κ - 1) with hε
  have hκM : κ - 1 ≤ s * M := by linarith
  have hε0 : 0 ≤ ε := mul_nonneg (mul_nonneg hf0 hD0) (by linarith)
  have hM0 : 0 ≤ M := by
    have : 0 < s * M := by linarith
    exact (pos_of_mul_pos_right this hs.le).le
  have hεE : ε ≤ Eb := by
    have h1 : f * D * (κ - 1) ≤ f * D * (s * M) :=
      mul_le_mul_of_nonneg_left hκM (mul_nonneg hf0 hD0)
    have h2 : f * (D * s) * M ≤ f * U * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDs hf0) hM0
    have h3 : f * D * (s * M) = f * (D * s) * M := by ring
    linarith
  have hε1 : ε ≤ 1 := hεE.trans hE1
  have hWs : W ≤ wb * s := by
    have h1 : B * s ≤ wb * s := mul_le_mul_of_nonneg_right hBw hs.le
    have h2 : 0 ≤ wp * p := mul_nonneg hwp hp0
    linarith
  have hDW : D * W ≤ U * wb := by
    have h1 : D * W ≤ D * (wb * s) := mul_le_mul_of_nonneg_left hWs hD0
    have h2 : D * (wb * s) = (D * s) * wb := by ring
    have h3 := mul_le_mul_of_nonneg_right hDs hwb
    linarith
  set C : ℝ := κ - (2 * ε - ε ^ 2) * W with hC
  have h2e : 0 ≤ 2 * ε - ε ^ 2 := by
    have : 2 * ε - ε ^ 2 = ε * (2 - ε) := by ring
    rw [this]; exact mul_nonneg hε0 (by linarith)
  have hf' : 2 * f + 2 * f * (U * wb) ≤ 1 := by
    have : 2 * f * (1 + wb * U) = 2 * f + 2 * f * (U * wb) := by ring
    linarith
  have hfpos : 0 < 1 - 2 * f * (U * wb) := by
    rcases hf0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · linarith
  have hCm1 : (κ - 1) * (1 - 2 * f * (U * wb)) ≤ C - 1 := by
    have h1 : (2 * ε - ε ^ 2) * W ≤ 2 * ε * W := by
      have : 0 ≤ ε ^ 2 * W := mul_nonneg (sq_nonneg _) hW0
      have e : (2 * ε - ε ^ 2) * W = 2 * ε * W - ε ^ 2 * W := by ring
      linarith
    have h2 : 2 * ε * W = (κ - 1) * (2 * f * (D * W)) := by rw [hε]; ring
    have h3 : (κ - 1) * (2 * f * (D * W)) ≤ (κ - 1) * (2 * f * (U * wb)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDW (by linarith)) (by linarith)
    have e : (κ - 1) * (1 - 2 * f * (U * wb)) = (κ - 1) - (κ - 1) * (2 * f * (U * wb)) := by ring
    rw [hC]; linarith
  have hC1 : 1 < C := by
    have : 0 < (κ - 1) * (1 - 2 * f * (U * wb)) := mul_pos (by linarith) hfpos
    linarith
  have hCK : C ≤ Ka := by
    have : 0 ≤ (2 * ε - ε ^ 2) * W := mul_nonneg h2e hW0
    rw [hC]; linarith
  have hpay : 2 * ε * n ≤ (C - 1) * β1 := by
    have h1 : 2 * ε * n = (κ - 1) * (2 * f) * β1 := by rw [hε, ← hDn]; ring
    have h2 : 2 * f ≤ 1 - 2 * f * (U * wb) := by linarith
    rw [h1]
    calc (κ - 1) * (2 * f) * β1 ≤ (κ - 1) * (1 - 2 * f * (U * wb)) * β1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) hβ0
      _ ≤ (C - 1) * β1 := mul_le_mul_of_nonneg_right hCm1 hβ0
  have hshift : κ - (2 * ε - ε ^ 2) * (∑ e ∈ Aᶜ, v e) ≤ C := by
    have := mul_le_mul_of_nonneg_left hvR h2e
    rw [hC]; linarith
  -- the capacity drop
  have hX : c * p + qv ≤ Ka - C := by
    have hF0 : 0 ≤ (2 - Eb) * f := mul_nonneg (by linarith) hf0
    have h1 : (2 - Eb) * ε * W ≤ (2 * ε - ε ^ 2) * W := by
      apply mul_le_mul_of_nonneg_right _ hW0
      have : ε * ε ≤ Eb * ε := mul_le_mul_of_nonneg_right hεE hε0
      have e : (2 - Eb) * ε = 2 * ε - Eb * ε := by ring
      have e2 : ε ^ 2 = ε * ε := by ring
      linarith
    have h2 : (2 - Eb) * ε * W = (2 - Eb) * f * D * ((κ - 1) * W) := by rw [hε]; ring
    have h3 : (κ - 1) * W ≥ (Ka - 1) * B * s - ((Ka - 1) * wp + τ * B * s) * p := by
      have : (κ - 1) * W = (Ka - 1) * B * s - ((Ka - 1) * wp + τ * B * s) * p + τ * wp * p ^ 2 := by
        rw [hκ, hW]; ring
      have : 0 ≤ τ * wp * p ^ 2 := by positivity
      linarith
    have h4 : D * (Ka - 1) * wp ≤ U * M * wp := by
      have h0 : D * (Ka - 1) ≤ D * (s * M) := mul_le_mul_of_nonneg_left (by linarith) hD0
      have h5 : (D * s) * M ≤ U * M := mul_le_mul_of_nonneg_right hDs hM0
      have e : D * (s * M) = (D * s) * M := by ring
      exact mul_le_mul_of_nonneg_right (by linarith) hwp
    have h6 : D * (τ * B * s) ≤ τ * wb * U := by
      have : D * (τ * B * s) = τ * B * (D * s) := by ring
      rw [this]
      have hτB : 0 ≤ τ * B := mul_nonneg hτ hB
      calc τ * B * (D * s) ≤ τ * B * U := mul_le_mul_of_nonneg_left hDs hτB
        _ ≤ τ * wb * U :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBw hτ) hU0
    have h7 : (2 - Eb) * f * D * ((κ - 1) * W) ≥
        qv - (2 - Eb) * f * U * (τ * wb + wp * M) * p := by
      have hFD : 0 ≤ (2 - Eb) * f * D := mul_nonneg hF0 hD0
      have e1 := mul_le_mul_of_nonneg_left h3 hFD
      have e2 : (2 - Eb) * f * D * (((Ka - 1) * wp + τ * B * s) * p) ≤
          (2 - Eb) * f * (U * M * wp + τ * wb * U) * p := by
        have hY : D * ((Ka - 1) * wp + τ * B * s) ≤ U * M * wp + τ * wb * U := by
          have e : D * ((Ka - 1) * wp + τ * B * s) = D * (Ka - 1) * wp + D * (τ * B * s) := by ring
          linarith
        have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY hF0) hp0
        have e1 : (2 - Eb) * f * D * (((Ka - 1) * wp + τ * B * s) * p) =
            (2 - Eb) * f * (D * ((Ka - 1) * wp + τ * B * s)) * p := by ring
        have e2 : (2 - Eb) * f * (U * M * wp + τ * wb * U) * p =
            (2 - Eb) * f * (U * M * wp + τ * wb * U) * p := rfl
        linarith
      rw [hqdef]
      have e3 : (2 - Eb) * f * D * ((Ka - 1) * B * s - ((Ka - 1) * wp + τ * B * s) * p) =
          (2 - Eb) * f * (β1 / n) * (Ka - 1) * B * s -
            (2 - Eb) * f * D * (((Ka - 1) * wp + τ * B * s) * p) := by rw [hDdef]; ring
      have e4 : (2 - Eb) * f * U * (τ * wb + wp * M) * p =
          (2 - Eb) * f * (U * M * wp + τ * wb * U) * p := by ring
      linarith
    have hKC : Ka - C = τ * p + (2 * ε - ε ^ 2) * W := by rw [hC, hκ]; ring
    rw [hKC, hcdef]
    have e5 : (τ - (2 - Eb) * f * U * (τ * wb + wp * M)) * p =
        τ * p - (2 - Eb) * f * U * (τ * wb + wp * M) * p := by ring
    linarith
  have hqv0 : 0 ≤ qv := by
    rw [hqdef]
    have : 0 ≤ (2 - Eb) * f := mul_nonneg (by linarith) hf0
    have : 0 ≤ β1 / n := hD0
    have : 0 ≤ Ka - 1 := by linarith
    positivity
  have hgain := curvedGain_ge hK1 hc hqv0 hp0 hX
  refine ⟨hK1, hβ0, κ, C, ε, v, by linarith, hcap, hε0, hε1, hv0, hvf, hC1, hCK, hshift,
    hpay, hspend.trans (mul_le_mul_of_nonneg_left hgain hn.le)⟩

end PoissonReserve.Paper1
