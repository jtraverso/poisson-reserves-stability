module

public import PoissonReserve.Paper1.CreditBonus

/-!
# P3: the weighted credit schedule, assembled (R038 §3, R039 §§1–2)

The schedule on depths `a ≤ A₀` uses private credit `τ_a`, derivative bound `d_a` and the reserve
`(w₀ - w₁ a/s) s - w_p p`; beyond the horizon plain capacities are used. With
`e_a = (τ_a - 2 w_p E) d_a` and `h_a = (w₀ - w₁ a/s) d_a`, the sequences

`β_a = Σ_{k=a}^{A₀} e_k (n-k)/s²`,  `α_a = Σ_{i=a}^{A₀} (2-E) f h_i β_{i+1}`

satisfy the recurrences of `early_state`; `eps_le_budget` gives `ε_a ≤ E` from the integrated budget
`f ∫₀ᴸ φ ≤ E` with `τ_a d_a ≤ φ(a/s)`; `credit_contraction` then gives the weighted moment bound
(`weighted_contraction`), and `bonus_lower` bounds the root bonus `α₀` (`weighted_bonus`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1
open R019

/-- `β_a = Σ_{k=a}^{A} e_k (n-k)/s²`. -/
def betaSeq (e : ℕ → ℝ) (n A : ℕ) (s : ℝ) (a : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico a (A + 1), e k * ((n - k : ℕ) : ℝ) / s ^ 2

/-- `α_a = Σ_{i=a}^{A} c h_i β_{i+1}`. -/
def alphaSeq (c : ℝ) (hk e : ℕ → ℝ) (n A : ℕ) (s : ℝ) (a : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico a (A + 1), c * hk i * betaSeq e n A s (i + 1)

theorem betaSeq_succ (e : ℕ → ℝ) (n A : ℕ) (s : ℝ) {a : ℕ} (ha : a ≤ A) :
    betaSeq e n A s a = betaSeq e n A s (a + 1) + e a * ((n - a : ℕ) : ℝ) / s ^ 2 := by
  unfold betaSeq
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a < A + 1)]; ring

theorem betaSeq_of_gt (e : ℕ → ℝ) (n A : ℕ) (s : ℝ) {a : ℕ} (ha : A + 1 ≤ a) :
    betaSeq e n A s a = 0 := by
  unfold betaSeq; rw [Finset.Ico_eq_empty_of_le ha, Finset.sum_empty]

theorem betaSeq_nonneg (e : ℕ → ℝ) (n A : ℕ) (s : ℝ) (he : ∀ k ≤ A, 0 ≤ e k) (a : ℕ) :
    0 ≤ betaSeq e n A s a := by
  unfold betaSeq
  refine Finset.sum_nonneg fun k hk => ?_
  have := he k (by have := Finset.mem_Ico.1 hk; omega)
  positivity

theorem alphaSeq_succ (c : ℝ) (hk e : ℕ → ℝ) (n A : ℕ) (s : ℝ) {a : ℕ} (ha : a ≤ A) :
    alphaSeq c hk e n A s a =
      alphaSeq c hk e n A s (a + 1) + c * hk a * betaSeq e n A s (a + 1) := by
  unfold alphaSeq
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a < A + 1)]; ring

theorem alphaSeq_of_gt (c : ℝ) (hk e : ℕ → ℝ) (n A : ℕ) (s : ℝ) {a : ℕ} (ha : A + 1 ≤ a) :
    alphaSeq c hk e n A s a = 0 := by
  unfold alphaSeq; rw [Finset.Ico_eq_empty_of_le ha, Finset.sum_empty]

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Weighted credit contraction** (R038 §3 with the R039 integrated budget). -/
theorem weighted_contraction (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (hq0 : q ∅ = 1)
    (P : Finset E) (K τ d : ℕ → ℝ) (j A₀ : ℕ) (hj : A₀ + 2 ≤ j)
    (s w₀ w₁ wp f Ef k L : ℝ) (φ : ℝ → ℝ)
    (hs : 0 < s) (hf : 0 < f) (hE0 : 0 ≤ Ef) (hE1 : Ef ≤ 1) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hwp : 0 ≤ wp) (hk : 1 ≤ (k - 2 * Ef * w₀ - 2 * f) * s)
    (hK : ∀ a, a + 2 ≤ j → 1 ≤ K a)
    -- the early depths
    (hK0 : ∀ a ≤ A₀, 0 < K a) (hτ : ∀ a ≤ A₀, 0 ≤ τ a) (hτE : ∀ a ≤ A₀, 2 * wp * Ef ≤ τ a)
    (hline : ∀ a ≤ A₀, k * s ≤ K a - τ a * a) (hd0 : ∀ a ≤ A₀, 0 ≤ d a)
    (hd : ∀ a ≤ A₀, d a * K a ^ 2 ≤ s ^ 2) (hR : ∀ a ≤ A₀, 0 ≤ (w₀ - w₁ * a / s) * s - wp * a)
    (hκ : ∀ A : Finset E, A.card ≤ A₀ → 0 < K A.card - τ A.card * (A ∩ P).card)
    (hcap : ∀ A : Finset E, A.card ≤ A₀ → Capacity q A (K A.card - τ A.card * (A ∩ P).card))
    (hres : ∀ A : Finset E, A.card ≤ A₀ → ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * v f) ≤ privInd P e) ∧
      (w₀ - w₁ * A.card / s) * s - wp * (A ∩ P).card ≤ ∑ e ∈ Aᶜ, v e)
    -- the late depths
    (hKlate : ∀ A : Finset E, A₀ < A.card → A.card + 2 ≤ j → 1 < K A.card)
    (hcapLate : ∀ A : Finset E, A₀ < A.card → A.card + 2 ≤ j → Capacity q A (K A.card))
    -- the integrated budget
    (hL : 0 ≤ L) (hAL : (A₀ : ℝ) ≤ L * s) (hφ : AntitoneOn φ (Icc 0 L))
    (hφ0 : ∀ u ∈ Icc 0 L, 0 ≤ φ u) (hτd : ∀ a ∈ Finset.Ioc 0 A₀, τ a * d a ≤ φ (a / s))
    (hU : f * ∫ u in (0 : ℝ)..L, φ u ≤ Ef)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (j.factorial : ℝ) * arrayCoefficient q b j ≤
      (∑ e, b e * q {e}) ^ j * (uniformProduct K j 0 * Real.exp (-alphaSeq ((2 - Ef) * f)
        (fun a => (w₀ - w₁ * a / s) * d a) (fun a => (τ a - 2 * wp * Ef) * d a)
        (j - 1) A₀ s 0)) := by
  set e : ℕ → ℝ := fun a => (τ a - 2 * wp * Ef) * d a with he
  set hk' : ℕ → ℝ := fun a => (w₀ - w₁ * a / s) * d a with hhk
  set β := betaSeq e (j - 1) A₀ s with hβdef
  set α := alphaSeq ((2 - Ef) * f) hk' e (j - 1) A₀ s with hαdef
  have he0 : ∀ a ≤ A₀, 0 ≤ e a := fun a ha =>
    mul_nonneg (by linarith [hτE a ha]) (hd0 a ha)
  have hβrec : ∀ a ≤ A₀, β a = β (a + 1) + e a * ((j - 1 - a : ℕ) : ℝ) / s ^ 2 :=
    fun a ha => betaSeq_succ e (j - 1) A₀ s ha
  have hβA : β (A₀ + 1) = 0 := betaSeq_of_gt e (j - 1) A₀ s le_rfl
  have hstate : ∀ A : Finset E, A.card + 2 ≤ j → CreditState q P K β α j A := by
    intro A hA
    by_cases hAA : A.card ≤ A₀
    · have hεb := eps_le_budget β e φ (j - 1) A₀ A.card s f L hs hf.le hL hAL hAA (by omega)
        hφ hφ0 (fun k hk => he0 k (Finset.mem_Ioc.1 hk).2)
        (fun k hk => by
          have hk2 := (Finset.mem_Ioc.1 hk).2
          have h2 : 0 ≤ 2 * wp * Ef * d k := by
            have := hd0 k hk2; positivity
          calc e k = τ k * d k - 2 * wp * Ef * d k := by simp only [he]; ring
            _ ≤ τ k * d k := by linarith
            _ ≤ φ (k / s) := hτd k hk)
        hβA hβrec
      refine early_state q P K β α τ d j A hA s w₀ w₁ wp f Ef k hs hf hE1 hw₁ hwp hw₀
        (betaSeq_nonneg e (j - 1) A₀ s he0 _) (hK0 _ hAA) (hκ A hAA) (hcap A hAA) (hres A hAA)
        (hτ _ hAA) (hline _ hAA) (hd0 _ hAA) (hd _ hAA) (hR _ hAA) hk (hεb.trans hU)
        (hβrec _ hAA) ?_
      show alphaSeq _ hk' e _ _ _ _ = alphaSeq _ hk' e _ _ _ _ + _
      rw [alphaSeq_succ _ _ _ _ _ _ hAA, hhk]
      ring
    · push Not at hAA
      exact late_state q P K β α j A (hKlate A hAA hA) (hcapLate A hAA hA)
        (betaSeq_of_gt e (j - 1) A₀ s (by omega)) (betaSeq_of_gt e (j - 1) A₀ s (by omega))
        (alphaSeq_of_gt _ _ e (j - 1) A₀ s (by omega)) (alphaSeq_of_gt _ _ e (j - 1) A₀ s (by omega))
  exact credit_contraction q hq hq0 P K β α j (by omega)
    (betaSeq_of_gt e (j - 1) A₀ s (by omega)) (alphaSeq_of_gt _ _ e (j - 1) A₀ s (by omega))
    hstate hK b hb

/-- **The root bonus of the weighted schedule** (R039 §2), with `x = 1/s`, `t = (j-1)/s`,
`e(u) = (τ(u) - 2 w_p E) d(u)` and `h(u) = (w₀ - w₁ u) d(u)` sampled on the grid. -/
theorem weighted_bonus (τf df : ℝ → ℝ) (j A₀ : ℕ) (hj : A₀ + 2 ≤ j)
    (s w₀ w₁ wp f Ef L v : ℝ) (hs : 0 < s) (hf : 0 ≤ f) (hE1 : Ef ≤ 2)
    (hv : s⁻¹ ≤ v) (hLt : L ≤ ((j - 1 : ℕ) : ℝ) / s)
    (hAL : (A₀ : ℝ) * s⁻¹ ≤ L) (hLA : L ≤ ((A₀ : ℝ) + 1) * s⁻¹)
    (he : AntitoneOn (fun u => (τf u - 2 * wp * Ef) * df u) (Icc 0 L))
    (hh : AntitoneOn (fun u => (w₀ - w₁ * u) * df u) (Icc 0 L))
    (he0 : ∀ u ∈ Icc 0 L, 0 ≤ (τf u - 2 * wp * Ef) * df u)
    (hh0 : ∀ u ∈ Icc 0 L, 0 ≤ (w₀ - w₁ * u) * df u)
    (hG : IntervalIntegrable (fun z => (((j - 1 : ℕ) : ℝ) / s - z) * ((τf z - 2 * wp * Ef) * df z) *
      ((∫ u in (0 : ℝ)..z, (w₀ - w₁ * u) * df u) - s⁻¹ * ((w₀ - w₁ * max 0 (z - v)) *
        df (max 0 (z - v))))) volume 0 L) :
    (2 - Ef) * f * ∫ z in (0 : ℝ)..L, (((j - 1 : ℕ) : ℝ) / s - z) *
        ((τf z - 2 * wp * Ef) * df z) *
        ((∫ u in (0 : ℝ)..z, (w₀ - w₁ * u) * df u) - s⁻¹ * ((w₀ - w₁ * max 0 (z - v)) *
          df (max 0 (z - v))))
      ≤ alphaSeq ((2 - Ef) * f) (fun a => (w₀ - w₁ * a / s) * df (a * s⁻¹))
          (fun a => (τf (a * s⁻¹) - 2 * wp * Ef) * df (a * s⁻¹)) (j - 1) A₀ s 0 / s := by
  set ef : ℝ → ℝ := fun u => (τf u - 2 * wp * Ef) * df u with hef
  set hf' : ℝ → ℝ := fun u => (w₀ - w₁ * u) * df u with hhf
  have hc : 0 ≤ (2 - Ef) * f := mul_nonneg (by linarith) hf
  have := bonus_lower (alphaSeq ((2 - Ef) * f) (fun a => (w₀ - w₁ * a / s) * df (a * s⁻¹))
      (fun a => ef (a * s⁻¹)) (j - 1) A₀ s)
    (betaSeq (fun a => ef (a * s⁻¹)) (j - 1) A₀ s) ef hf' (j - 1) A₀ s ((2 - Ef) * f) L v hs hc
    (by omega) hv hLt hAL hLA he hh he0 hh0 hG
    (betaSeq_of_gt _ _ _ _ le_rfl) (fun k hk => betaSeq_succ _ _ _ _ hk)
    (alphaSeq_of_gt _ _ _ _ _ _ le_rfl)
    (fun a ha => by
      rw [alphaSeq_succ _ _ _ _ _ _ ha]
      simp only [hhf]
      ring)
  simpa [hef, hhf] using this

end PoissonReserve.Paper1
