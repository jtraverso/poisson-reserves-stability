module

public import PoissonReserve.Paper1.AdaptiveStates
public import PoissonReserve.Paper1.AdaptiveJoint

/-!
# The adaptive reader with the joint step (09173)

`adaptive_statesJ` is `adaptive_statesC` where each early depth uses either the step of
`adaptive_state` or the joint step `adaptive_state_joint`, which keeps the private pins in
the reserve and lowers the private charge.  The credit of depth `a` is `cc a`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E' : Type*} [Fintype E'] [DecidableEq E']

/-- **The adaptive reader with a joint mode per depth** (09173, «Conservar las fijaciones privadas»). -/
theorem adaptive_statesJ (q : Finset E' → ℝ) (P : Finset E')
    (K τ wb U f Eb M k d H e u : ℕ → ℝ) (j A₀ : ℕ) (s w₀ w₁ wp v : ℝ)
    (hs : 0 < s) (hvs : 1 ≤ v * s) (hv0 : 0 ≤ v) (hwp : 0 ≤ wp)
    (hf0 : ∀ a ≤ A₀, 0 ≤ f a) (hf : ∀ a ≤ A₀, 2 * f a * (1 + wb a * U a) ≤ 1)
    (hU0 : ∀ a ≤ A₀, 0 ≤ U a) (hwb : ∀ a ≤ A₀, 0 ≤ wb a)
    (hEf : ∀ a ≤ A₀, f a * U a * M a ≤ Eb a) (hE1 : ∀ a ≤ A₀, Eb a ≤ 1)
    (hτ : ∀ a ≤ A₀, 0 ≤ τ a)
    (hB : ∀ a ≤ A₀, 0 ≤ w₀ - w₁ * a / s) (hBw : ∀ a ≤ A₀, w₀ - w₁ * a / s ≤ wb a)
    (hKM : ∀ a ≤ A₀, K a ≤ s * M a) (hkK : ∀ a ≤ A₀, k a * s ≤ K a) (hkv : ∀ a ≤ A₀, v ≤ k a)
    (hd0 : ∀ a ≤ A₀, 0 ≤ d a) (hd : ∀ a ≤ A₀, d a * M a ^ 2 ≤ 1)
    (cc : ℕ → ℝ)
    (hmode : ∀ a ≤ A₀, cc a = τ a - (2 - Eb a) * f a * U a * (τ a * wb a + wp * M a) ∨
      ∃ g R Bm : ℝ, 1 ≤ 2 * g * (1 + wb a * U a) ∧ U a * M a ≤ 2 * Eb a * (1 + wb a * U a) ∧
        U a * wp * M a ≤ τ a * (1 + wb a * U a) ∧ 0 ≤ Bm ∧ Bm ≤ w₀ - w₁ * a / s ∧
        R * (1 + wb a * U a) ≤ (k a - v) * Bm * (U a * wp) ∧
        cc a = τ a - (2 - Eb a) * g * U a * max 0 (τ a * wb a + wp * M a - R))
    (hc : ∀ a ≤ A₀, 0 ≤ cc a)
    (he0 : ∀ a ≤ A₀, 0 ≤ e a)
    (he : ∀ a ≤ A₀, e a ≤ cc a * d a)
    (hH0 : ∀ a ≤ A₀, 0 ≤ H a) (hKu : ∀ a ≤ A₀, K a ≤ s * u a)
    (hH : ∀ a ≤ A₀, H a ≤ (2 - Eb a) * f a / M a + (2 - Eb a) * f a * d a * (M a - u a))
    (hR : ∀ a ≤ A₀, 0 ≤ (w₀ - w₁ * a / s) * s - wp * a)
    (hκ : ∀ A : Finset E', A.card ≤ A₀ → 1 < K A.card - τ A.card * (A ∩ P).card)
    (hcap : ∀ A : Finset E', A.card ≤ A₀ → Capacity q A (K A.card - τ A.card * (A ∩ P).card))
    (hres : ∀ A : Finset E', A.card ≤ A₀ → ∃ v : E' → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * v f) ≤ privInd P e) ∧
      (w₀ - w₁ * A.card / s) * s - wp * (A ∩ P).card ≤ ∑ e ∈ Aᶜ, v e)
    (hD : ∀ a ≤ A₀, a + 2 ≤ j →
      betaSeq e (j - 1) A₀ s (a + 1) * s ≤ U a * ((j - 1 - a : ℕ) : ℝ))
    (hKlate : ∀ A : Finset E', A₀ < A.card → A.card + 2 ≤ j → 1 < K A.card)
    (hcapLate : ∀ A : Finset E', A₀ < A.card → A.card + 2 ≤ j → Capacity q A (K A.card)) :
    ∀ A : Finset E', A.card + 2 ≤ j →
      CreditStateC q P K (betaSeq e (j - 1) A₀ s)
        (alphaSeq 1 (fun a => H a * (w₀ - w₁ * a / s)) e (j - 1) A₀ s) j A := by
  set β := betaSeq e (j - 1) A₀ s with hβdef
  set hk' : ℕ → ℝ := fun a => H a * (w₀ - w₁ * a / s) with hhk
  set α := alphaSeq 1 hk' e (j - 1) A₀ s with hαdef
  have hβrec : ∀ a ≤ A₀, β a = β (a + 1) + e a * ((j - 1 - a : ℕ) : ℝ) / s ^ 2 :=
    fun a ha => betaSeq_succ e (j - 1) A₀ s ha
  have hβ0 : ∀ a, 0 ≤ β a := betaSeq_nonneg e (j - 1) A₀ s he0
  intro A hA
  by_cases hAA : A.card ≤ A₀
  · set a := A.card with ha
    set p : ℝ := ((A ∩ P).card : ℝ) with hp
    set n : ℝ := ((j - 1 - a : ℕ) : ℝ) with hn
    set c : ℝ := cc a with hcdef
    set B : ℝ := w₀ - w₁ * a / s with hBdef
    have hpa : p ≤ a := by
      have h : (A ∩ P).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      rw [hp]; exact_mod_cast h
    have hp0 : 0 ≤ p := by positivity
    have hn0 : 0 < n := by
      have : 0 < j - 1 - a := by omega
      rw [hn]; exact_mod_cast this
    have hK1 : 1 < K a := by
      have := hκ A hAA
      have : 0 ≤ τ a * p := mul_nonneg (hτ a hAA) hp0
      linarith
    have hW0 : 0 ≤ B * s - wp * p := by
      have h1 := hR a hAA
      have h2 : wp * p ≤ wp * a := mul_le_mul_of_nonneg_left hpa hwp
      simp only [hBdef]; linarith
    have hF0 : 0 ≤ (2 - Eb a) * f a := mul_nonneg (by linarith [hE1 a hAA]) (hf0 a hAA)
    have hsp := adaptive_spend (n := n) (p := p) (Ka := K a) (s := s) (M := M a) (k := k a)
      (v := v) (B := B) (Bmin := 0) (LD := 0) (c := c) (F := (2 - Eb a) * f a)
      (β1 := β (a + 1)) (d := d a) (dβ := β a - β (a + 1)) (dα := α a - α (a + 1))
      (H := H a) (X := 0) (u := u a)
      hn0 hp0 hK1 hs (hKM a hAA) (hkK a hAA) hvs (hkv a hAA) (hc a hAA) hF0 (hβ0 _) (hB a hAA)
      le_rfl le_rfl (by
        have : 0 ≤ β (a + 1) / n * s := by
          have := hβ0 (a + 1); positivity
        exact this) (hd0 a hAA) (hd a hAA)
      (by
        rw [hβrec a hAA]
        have h1 : e a * n ≤ c * d a * n := mul_le_mul_of_nonneg_right (he a hAA) hn0.le
        have e1 : β (a + 1) + e a * n / s ^ 2 - β (a + 1) = e a * n / s ^ 2 := by ring
        rw [e1, div_le_div_iff_of_pos_right (by positivity)]
        linarith) (hKu a hAA)
      (hH a hAA)
      (by simp)
      (by
        rw [hαdef, alphaSeq_succ _ _ _ _ _ _ hAA]
        have e1 : alphaSeq 1 hk' e (j - 1) A₀ s (a + 1) + 1 * hk' a * betaSeq e (j - 1) A₀ s (a + 1)
            - alphaSeq 1 hk' e (j - 1) A₀ s (a + 1) = H a * B * β (a + 1) := by
          simp only [hhk, hBdef, hβdef]; ring
        rw [e1]; simp)
    rcases hmode a hAA with hm | ⟨g, R, Bm, hg, hEq, hjt, hBm0, hBm, hRb, hm⟩
    · refine adaptive_state q P K β α j A hA s (τ a) (wb a) (U a) (f a) (Eb a) (M a) B wp c
        ((2 - Eb a) * f a * (β (a + 1) / n) * (K a - 1) * B * s)
        hs (hf0 a hAA) (hf a hAA) (hU0 a hAA) (hwb a hAA) (hEf a hAA) (hE1 a hAA) (hτ a hAA) hwp
        (hB a hAA) (hBw a hAA) (hKM a hAA) (hκ A hAA) hW0 (hcap A hAA) (hres A hAA) (hβ0 _)
        (hD a hAA hA) hm (hc a hAA) rfl ?_
      simpa using hsp
    · have hkK' : (k a - v) * s ≤ K a - 1 := by
        have := hkK a hAA
        have e : (k a - v) * s = k a * s - v * s := by ring
        linarith
      refine adaptive_state_joint q P K β α j A hA s (τ a) (wb a) (U a) (f a) g (Eb a) (M a) B wp c
        ((2 - Eb a) * f a * (β (a + 1) / n) * (K a - 1) * B * s) (k a) v Bm R
        hs (hf0 a hAA) (hf a hAA) hg (hU0 a hAA) (hwb a hAA) hEq (hE1 a hAA) (hτ a hAA) hwp
        (hB a hAA) (hBw a hAA) (hKM a hAA) hjt (by linarith [hkv a hAA]) hkK' hBm0 hBm hRb
        (hκ A hAA) hW0 (hcap A hAA) (hres A hAA) (hβ0 _)
        (hD a hAA hA) hm (hc a hAA) rfl ?_
      simpa using hsp
  · push Not at hAA
    exact (late_state q P K β α j A (hKlate A hAA hA) (hcapLate A hAA hA)
      (betaSeq_of_gt e (j - 1) A₀ s (by omega)) (betaSeq_of_gt e (j - 1) A₀ s (by omega))
      (alphaSeq_of_gt _ _ e (j - 1) A₀ s (by omega))
      (alphaSeq_of_gt _ _ e (j - 1) A₀ s (by omega))).toC

end PoissonReserve.Paper1
