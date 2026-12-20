module

public import PoissonReserve.Paper1.ColdWindow
public import PoissonReserve.Paper1.BonusIntegral
public import PoissonReserve.Paper1.ReserveR037
public import PoissonReserve.Paper1.ReaderBox

/-!
# Lemmas for the warm window

* `lineValue_le_rank`: on a density box (`B/s ∈ [b₀,b₁]`, reciprocal pairs `Q/(2s)·… ∈ [q₀,q₁]`)
  with rank loss `Δ/s ≥ r₀` (`Δ = 2s - r`), a price line is at most
  `s (d + 2w - w r₀ + max(2q_h q₀, 2q_h q₁) + max(v_B b₀, v_B b₁) + (u - w) a/s) - τ p`.
* `CreditState.toC`: the plain credit state gives the curved one.
* `weighted_statesC`: the weighted schedule of R038–R039 gives a curved credit state at every
  depth, with `β = betaSeq`, `α = alphaSeq`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem lineValue_le_rank (net : RedirectionIncidence E B) (π : PriceR ℝ) (A : Finset E)
    (hw : 0 ≤ π.w) (hs : 0 < (Fintype.card B : ℝ))
    {q0 q1 b0 b1 r0 : ℝ}
    (hq0 : q0 ≤ ((reciprocalBlocks net).card : ℝ) / (2 * Fintype.card B))
    (hq1 : ((reciprocalBlocks net).card : ℝ) / (2 * Fintype.card B) ≤ q1)
    (hb0 : b0 ≤ ((branchBlocks net).card : ℝ) / Fintype.card B)
    (hb1 : ((branchBlocks net).card : ℝ) / Fintype.card B ≤ b1)
    (hr : r0 ≤ (2 * (Fintype.card B : ℝ) - Fintype.card E) / Fintype.card B) :
    lineValue net π A ≤ (Fintype.card B : ℝ) *
      ((π.d + 2 * π.w - π.w * r0 + max (2 * π.qh * q0) (2 * π.qh * q1) +
        max (π.vB * b0) (π.vB * b1)) + (π.u - π.w) * ((A.card : ℝ) / Fintype.card B)) -
      π.t * ((A ∩ privEdges net).card : ℝ) := by
  have hp : (A.filter fun e => net.requester e = none) = A ∩ privEdges net := by
    ext e; simp [privEdges]
  set s : ℝ := (Fintype.card B : ℝ) with hsdef
  set qd : ℝ := ((reciprocalBlocks net).card : ℝ) / (2 * s) with hqd
  set bd : ℝ := ((branchBlocks net).card : ℝ) / s with hbd
  have hQ : ((reciprocalBlocks net).card : ℝ) = s * (2 * qd) := by
    rw [hqd]; field_simp
  have hB : ((branchBlocks net).card : ℝ) = s * bd := by rw [hbd, mul_div_cancel₀ _ hs.ne']
  have hE : (Fintype.card E : ℝ) ≤ s * (2 - r0) := by
    have := (le_div_iff₀ hs).1 hr; nlinarith
  have hmq : π.qh * (2 * qd) ≤ max (2 * π.qh * q0) (2 * π.qh * q1) := by
    rcases le_total 0 π.qh with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hmb : π.vB * bd ≤ max (π.vB * b0) (π.vB * b1) := by
    rcases le_total 0 π.vB with h | h
    · exact (mul_le_mul_of_nonneg_left hb1 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hb0 h).trans (le_max_left _ _)
  unfold lineValue
  rw [hQ, hB, hp]
  have hwE : π.w * (Fintype.card E : ℝ) ≤ π.w * (s * (2 - r0)) := mul_le_mul_of_nonneg_left hE hw
  have hua : s * ((π.u - π.w) * ((A.card : ℝ) / s)) = (π.u - π.w) * A.card := by
    rw [show s * ((π.u - π.w) * ((A.card : ℝ) / s)) = (π.u - π.w) * ((A.card : ℝ) / s * s) by ring,
      div_mul_cancel₀ _ hs.ne']
  have h1 := mul_le_mul_of_nonneg_left hmq hs.le
  have h2 := mul_le_mul_of_nonneg_left hmb hs.le
  nlinarith [h1, h2, hwE, hua]

/-- The plain credit state is a curved one. -/
theorem CreditState.toC {q : Finset E → ℝ} {P : Finset E} {K β α : ℕ → ℝ} {j : ℕ} {A : Finset E}
    (h : CreditState q P K β α j A) : CreditStateC q P K β α j A := by
  obtain ⟨hK, hβ, κ, C, ε, v, h1, h2, h3, h4, h5, h6, hC, hCK, h7, h8, h9⟩ := h
  refine ⟨hK, hβ, κ, C, ε, v, h1, h2, h3, h4, h5, h6, hC, hCK, h7, h8, h9.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hK0 : 0 < K A.card := by linarith
  have hK1 : 0 < K A.card - 1 := by linarith
  have hKC : 0 ≤ K A.card - C := by linarith
  unfold curvedGain
  have : (K A.card - C) / K A.card ^ 2 ≤ (K A.card - C) / (K A.card * (K A.card - 1)) := by
    apply div_le_div_of_nonneg_left hKC (by positivity); nlinarith
  have : 0 ≤ (K A.card - C) ^ 2 / K A.card ^ 3 := by positivity
  linarith

variable {E' : Type*} [Fintype E'] [DecidableEq E']

/-- **The weighted schedule gives curved credit states** (R038 §3, R039 §1). -/
theorem weighted_statesC (q : Finset E' → ℝ) (P : Finset E') (K τ d : ℕ → ℝ) (j A₀ : ℕ)
    (s w₀ w₁ wp f Ef k L : ℝ) (φ : ℝ → ℝ)
    (hs : 0 < s) (hf : 0 < f) (hE0 : 0 ≤ Ef) (hE1 : Ef ≤ 1) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hwp : 0 ≤ wp) (hk : 1 ≤ (k - 2 * Ef * w₀ - 2 * f) * s)
    (hK0 : ∀ a ≤ A₀, 0 < K a) (hτ : ∀ a ≤ A₀, 0 ≤ τ a) (hτE : ∀ a ≤ A₀, 2 * wp * Ef ≤ τ a)
    (hline : ∀ a ≤ A₀, k * s ≤ K a - τ a * a) (hd0 : ∀ a ≤ A₀, 0 ≤ d a)
    (hd : ∀ a ≤ A₀, d a * K a ^ 2 ≤ s ^ 2) (hR : ∀ a ≤ A₀, 0 ≤ (w₀ - w₁ * a / s) * s - wp * a)
    (hκ : ∀ A : Finset E', A.card ≤ A₀ → 0 < K A.card - τ A.card * (A ∩ P).card)
    (hcap : ∀ A : Finset E', A.card ≤ A₀ → Capacity q A (K A.card - τ A.card * (A ∩ P).card))
    (hres : ∀ A : Finset E', A.card ≤ A₀ → ∃ v : E' → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * v f) ≤ privInd P e) ∧
      (w₀ - w₁ * A.card / s) * s - wp * (A ∩ P).card ≤ ∑ e ∈ Aᶜ, v e)
    (hKlate : ∀ A : Finset E', A₀ < A.card → A.card + 2 ≤ j → 1 < K A.card)
    (hcapLate : ∀ A : Finset E', A₀ < A.card → A.card + 2 ≤ j → Capacity q A (K A.card))
    (hL : 0 ≤ L) (hAL : (A₀ : ℝ) ≤ L * s) (hφ : AntitoneOn φ (Icc 0 L))
    (hφ0 : ∀ u ∈ Icc 0 L, 0 ≤ φ u) (hτd : ∀ a ∈ Finset.Ioc 0 A₀, τ a * d a ≤ φ (a / s))
    (hU : f * ∫ u in (0 : ℝ)..L, φ u ≤ Ef) :
    ∀ A : Finset E', A.card + 2 ≤ j →
      CreditStateC q P K (betaSeq (fun a => (τ a - 2 * wp * Ef) * d a) (j - 1) A₀ s)
        (alphaSeq ((2 - Ef) * f) (fun a => (w₀ - w₁ * a / s) * d a)
          (fun a => (τ a - 2 * wp * Ef) * d a) (j - 1) A₀ s) j A := by
  set e : ℕ → ℝ := fun a => (τ a - 2 * wp * Ef) * d a with he
  set hk' : ℕ → ℝ := fun a => (w₀ - w₁ * a / s) * d a with hhk
  set β := betaSeq e (j - 1) A₀ s with hβdef
  set α := alphaSeq ((2 - Ef) * f) hk' e (j - 1) A₀ s with hαdef
  have he0 : ∀ a ≤ A₀, 0 ≤ e a := fun a ha =>
    mul_nonneg (by linarith [hτE a ha]) (hd0 a ha)
  have hβrec : ∀ a ≤ A₀, β a = β (a + 1) + e a * ((j - 1 - a : ℕ) : ℝ) / s ^ 2 :=
    fun a ha => betaSeq_succ e (j - 1) A₀ s ha
  have hβA : β (A₀ + 1) = 0 := betaSeq_of_gt e (j - 1) A₀ s le_rfl
  intro A hA
  apply CreditState.toC
  by_cases hAA : A.card ≤ A₀
  · have hεb := eps_le_budget β e φ (j - 1) A₀ A.card s f L hs hf.le hL hAL hAA (by omega)
      hφ hφ0 (fun k hk => he0 k (Finset.mem_Ioc.1 hk).2)
      (fun k hk => by
        have hk2 := (Finset.mem_Ioc.1 hk).2
        have h2 : 0 ≤ 2 * wp * Ef * d k := by
          have := hd0 k hk2
          positivity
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

end PoissonReserve.Paper1
