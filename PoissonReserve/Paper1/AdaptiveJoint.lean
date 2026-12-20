module

public import PoissonReserve.Paper1.AdaptiveCredit

/-!
# The adaptive step keeping the private pins in the reserve (09173, `joint_state`)

In `adaptive_state` the spending is `ε = f D (κ - 1)` and the private part of the reserve
`W = s (B - w_p r)`, `r = p/s`, is paid at its worst.  The 09173 closure («Conservar las fijaciones
privadas en la reserva») spends

`ε = D (κ - 1) / (2 (Q - η r))`,   `Q = 1 + w̄ U`,   `η = U w_p`,

so that `1 + D W ≤ Q - η r` and `C - 1 ≥ (κ - 1)/(Q - η r)`.  If `τ Q ≥ η M`, the quotient
`(A - τ r)(B - w_p r)/(Q - η r)` (`A = (K_a - 1)/s`) is at least its tangent at `r = 0`:

`(A - τ r)(B - w_p r) Q - (A B - X r)(Q - η r) = r² (τ Q - η A)(w_p Q - η B)`,
`X = A w_p + τ B - η A B / Q`,

and the private charge `X` is reduced by `η A B / Q ≥ R`, any `R` with `R Q ≤ (k - v) B_min η`.
`adaptive_state_joint` gives the credit state with
`c = τ - (2 - E) g U max 0 (τ w̄ + w_p M - R)`, for any `g ≥ 1/(2Q)`, `f ≤ 1/(2Q)`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The tangent identity at `r = 0`, multiplied out (`A s = K - 1`, `den·s = Q s - η p`). -/
theorem joint_identity (A s τ p B wp Q η : ℝ) :
    s * ((A * s - τ * p) * (B * s - wp * p) * Q ^ 2) -
      (Q * s - η * p) * ((A * s) * B * s * Q - s * (A * wp * Q + τ * B * Q - η * A * B) * p) =
      s * p ^ 2 * (τ * Q - η * A) * (wp * Q - η * B) := by
  ring

set_option maxHeartbeats 1000000 in
/-- **The adaptive step with the private pins kept in the reserve** (09173). -/
theorem adaptive_state_joint (q : Finset E → ℝ) (P : Finset E) (K β α : ℕ → ℝ) (j : ℕ)
    (A : Finset E) (hA : A.card + 2 ≤ j)
    (s τ wb U f g Eb M B wp c qv k v Bm R : ℝ)
    (hs : 0 < s) (hf0 : 0 ≤ f) (hf : 2 * f * (1 + wb * U) ≤ 1) (hg : 1 ≤ 2 * g * (1 + wb * U))
    (hU0 : 0 ≤ U) (hwb : 0 ≤ wb) (hEq : U * M ≤ 2 * Eb * (1 + wb * U)) (hE1 : Eb ≤ 1)
    (hτ : 0 ≤ τ) (hwp : 0 ≤ wp) (hB : 0 ≤ B) (hBw : B ≤ wb)
    (hKM : K A.card ≤ s * M)
    (hjoint : U * wp * M ≤ τ * (1 + wb * U))
    (hkv : 0 ≤ k - v) (hkK : (k - v) * s ≤ K A.card - 1)
    (hBm0 : 0 ≤ Bm) (hBm : Bm ≤ B) (hR : R * (1 + wb * U) ≤ (k - v) * Bm * (U * wp))
    (hκ1 : 1 < K A.card - τ * (A ∩ P).card)
    (hW0 : 0 ≤ B * s - wp * (A ∩ P).card)
    (hcap : Capacity q A (K A.card - τ * (A ∩ P).card))
    (hres : ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * v f) ≤ privInd P e) ∧
      B * s - wp * (A ∩ P).card ≤ ∑ e ∈ Aᶜ, v e)
    (hβ0 : 0 ≤ β (A.card + 1))
    (hD : β (A.card + 1) * s ≤ U * ((j - 1 - A.card : ℕ) : ℝ))
    (hcdef : c = τ - (2 - Eb) * g * U * max 0 (τ * wb + wp * M - R)) (hc : 0 ≤ c)
    (hqdef : qv = (2 - Eb) * f * (β (A.card + 1) / ((j - 1 - A.card : ℕ) : ℝ)) *
      (K A.card - 1) * B * s)
    (hspend : (β A.card - β (A.card + 1)) * ((A ∩ P).card : ℝ) + (α A.card - α (A.card + 1)) ≤
      ((j - 1 - A.card : ℕ) : ℝ) * ((c * (A ∩ P).card + qv) / (K A.card * (K A.card - 1)) +
        (qv ^ 2 + 2 * (c * (A ∩ P).card) * qv) / K A.card ^ 3)) :
    CreditStateC q P K β α j A := by
  obtain ⟨v', hv0, hvf, hvR⟩ := hres
  have hn : (0 : ℝ) < ((j - 1 - A.card : ℕ) : ℝ) := by
    have : 0 < j - 1 - A.card := by omega
    exact_mod_cast this
  set n : ℝ := ((j - 1 - A.card : ℕ) : ℝ) with hndef
  set p : ℝ := ((A ∩ P).card : ℝ) with hpdef
  set Ka : ℝ := K A.card with hKa
  set β1 : ℝ := β (A.card + 1) with hβ1
  have hp0 : 0 ≤ p := by positivity
  have hK1 : 1 < Ka := by
    have : 0 ≤ τ * p := mul_nonneg hτ hp0
    linarith
  set D : ℝ := β1 / n with hDdef
  have hD0 : 0 ≤ D := div_nonneg hβ0 hn.le
  have hDn : D * n = β1 := by rw [hDdef]; field_simp
  have hDs : D * s ≤ U := by
    rw [hDdef, div_mul_eq_mul_div, div_le_iff₀ hn]; linarith
  set κ : ℝ := Ka - τ * p with hκ
  set W : ℝ := B * s - wp * p with hW
  set Q : ℝ := 1 + wb * U with hQ
  set η : ℝ := U * wp with hη
  have hQ1 : 1 ≤ Q := by have := mul_nonneg hwb hU0; linarith
  have hQ0 : 0 < Q := by linarith
  have hη0 : 0 ≤ η := mul_nonneg hU0 hwp
  set Aq : ℝ := (Ka - 1) / s with hAq
  have hAs : Aq * s = Ka - 1 := by rw [hAq]; field_simp
  have hM0 : 0 ≤ M := by
    have : 0 < s * M := by linarith
    exact (pos_of_mul_pos_right this hs.le).le
  have hAM : Aq ≤ M := by
    have : Aq * s ≤ M * s := by rw [hAs]; linarith
    exact le_of_mul_le_mul_right this hs
  have hA0 : 0 ≤ Aq := by
    have : 0 ≤ Aq * s := by rw [hAs]; linarith
    exact nonneg_of_mul_nonneg_left this hs
  have hAk : k - v ≤ Aq := by
    have : (k - v) * s ≤ Aq * s := by rw [hAs]; exact hkK
    exact le_of_mul_le_mul_right this hs
  -- the denominator `Q - η r`
  set den : ℝ := Q - η * p / s with hden
  have hdens : den * s = Q * s - η * p := by rw [hden]; field_simp
  have hWs : W / s = B - wp * p / s := by rw [hW]; field_simp
  have hWs0 : 0 ≤ W / s := div_nonneg hW0 hs.le
  have hden1 : 1 ≤ den := by
    have h1 : 0 ≤ U * (wb - B) := mul_nonneg hU0 (by linarith)
    have h2 : 0 ≤ U * (B - wp * p / s) := mul_nonneg hU0 (by rw [← hWs]; exact hWs0)
    have e : den = 1 + U * (wb - B) + U * (B - wp * p / s) := by rw [hden, hQ, hη]; ring
    linarith
  have hden0 : 0 < den := by linarith
  set ε : ℝ := D * (κ - 1) / (2 * den) with hε
  have hε0 : 0 ≤ ε := div_nonneg (mul_nonneg hD0 (by linarith)) (by linarith)
  -- `ε ≤ E`
  have hκQ : (κ - 1) * Q ≤ s * M * den := by
    have h1 : (κ - 1) * Q = (Ka - 1) * Q - τ * p * Q := by rw [hκ]; ring
    have h2 : (Ka - 1) * Q ≤ s * M * Q := mul_le_mul_of_nonneg_right (by linarith) hQ0.le
    have h3 : s * M * den * s = s * M * Q * s - M * η * p * s := by
      have : s * M * den * s = s * M * (den * s) := by ring
      rw [this, hdens]; ring
    have h3' : s * M * den = s * M * Q - M * η * p := by
      have := h3
      have e : (s * M * den - (s * M * Q - M * η * p)) * s = 0 := by linarith
      rcases mul_eq_zero.1 e with h | h
      · linarith
      · exact absurd h hs.ne'
    have h4 : M * η * p ≤ τ * p * Q := by
      have : M * η ≤ τ * Q := by rw [hη, hQ]; linarith
      exact mul_le_mul_of_nonneg_right this hp0 |>.trans_eq (by ring)
    linarith
  have hεE : ε ≤ Eb := by
    have h1 : (κ - 1) / den ≤ s * M / Q := by
      rw [div_le_div_iff₀ hden0 hQ0]; linarith
    have h2 : ε ≤ D * (s * M / Q) / 2 := by
      rw [hε]
      have : D * (κ - 1) / (2 * den) = D * ((κ - 1) / den) / 2 := by field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_left h1 hD0
      linarith
    have h3 : D * (s * M / Q) = (D * s) * M / Q := by ring
    have h4 : (D * s) * M / Q ≤ U * M / Q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDs hM0) hQ0.le
    have h5 : U * M / Q ≤ 2 * Eb := by rw [div_le_iff₀ hQ0]; linarith
    linarith
  have hε1 : ε ≤ 1 := hεE.trans hE1
  -- `D W ≤ den - 1`
  have hDW : D * W ≤ den - 1 := by
    have h1 : D * W = (D * s) * (W / s) := by field_simp
    have h2 : (D * s) * (W / s) ≤ U * (W / s) := mul_le_mul_of_nonneg_right hDs hWs0
    have h3 : U * (W / s) ≤ U * (wb - wp * p / s) := by
      apply mul_le_mul_of_nonneg_left _ hU0
      rw [hWs]; linarith
    have e : den - 1 = U * (wb - wp * p / s) := by rw [hden, hQ, hη]; ring
    linarith
  set C : ℝ := κ - (2 * ε - ε ^ 2) * W with hC
  have h2e : 0 ≤ 2 * ε - ε ^ 2 := by
    have : 2 * ε - ε ^ 2 = ε * (2 - ε) := by ring
    rw [this]; exact mul_nonneg hε0 (by linarith)
  have h2eW : 2 * ε * W = (κ - 1) * (D * W) / den := by rw [hε]; field_simp
  have hCm1 : (κ - 1) / den ≤ C - 1 := by
    have h1 : (2 * ε - ε ^ 2) * W ≤ 2 * ε * W := by
      have : 0 ≤ ε ^ 2 * W := mul_nonneg (sq_nonneg _) hW0
      have e : (2 * ε - ε ^ 2) * W = 2 * ε * W - ε ^ 2 * W := by ring
      linarith
    have h2 : (κ - 1) * (D * W) / den ≤ (κ - 1) * (den - 1) / den :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDW (by linarith)) hden0.le
    have h3 : (κ - 1) * (den - 1) / den = (κ - 1) - (κ - 1) / den := by field_simp
    rw [hC]; linarith
  have hC1 : 1 < C := by
    have : 0 < (κ - 1) / den := div_pos (by linarith) hden0
    linarith
  have hCK : C ≤ Ka := by
    have : 0 ≤ (2 * ε - ε ^ 2) * W := mul_nonneg h2e hW0
    have : 0 ≤ τ * p := mul_nonneg hτ hp0
    rw [hC]; linarith
  have hpay : 2 * ε * n ≤ (C - 1) * β1 := by
    have h1 : 2 * ε * n = β1 * ((κ - 1) / den) := by rw [hε, ← hDn]; field_simp
    rw [h1, mul_comm (C - 1)]
    exact mul_le_mul_of_nonneg_left hCm1 hβ0
  have hshift : κ - (2 * ε - ε ^ 2) * (∑ e ∈ Aᶜ, v' e) ≤ C := by
    have := mul_le_mul_of_nonneg_left hvR h2e
    rw [hC]; linarith
  -- the capacity drop
  set Y : ℝ := Aq * wp * Q + τ * B * Q - η * Aq * B with hY
  have hY0 : 0 ≤ Y := by
    have h1 : 0 ≤ wp * Q - η * B := by
      have : wp * Q - η * B = wp * (1 + U * (wb - B)) := by rw [hQ, hη]; ring
      rw [this]; exact mul_nonneg hwp (by have := mul_nonneg hU0 (sub_nonneg.2 hBw); linarith)
    have e : Y = Aq * (wp * Q - η * B) + τ * B * Q := by rw [hY]; ring
    rw [e]; exact add_nonneg (mul_nonneg hA0 h1) (mul_nonneg (mul_nonneg hτ hB) hQ0.le)
  set X' : ℝ := τ * wb + wp * M - R with hX'
  have hYX : Y ≤ Q * max 0 X' := by
    have h1 : Aq * wp * Q ≤ M * wp * Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAM hwp) hQ0.le
    have h2 : τ * B * Q ≤ τ * wb * Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBw hτ) hQ0.le
    have h3 : R * Q ≤ η * Aq * B := by
      have e1 : (k - v) * Bm * η ≤ Aq * B * η :=
        mul_le_mul_of_nonneg_right (mul_le_mul hAk hBm hBm0 hA0) hη0
      have e2 : η * Aq * B = Aq * B * η := by ring
      linarith [hR]
    have h4 : Y ≤ Q * X' := by
      have e : Q * X' = τ * wb * Q + M * wp * Q - R * Q := by rw [hX']; ring
      rw [e, hY]; linarith
    exact h4.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hQ0.le)
  have hkey : (κ - 1) * W * Q ^ 2 ≥ den * ((Ka - 1) * B * s * Q - s * Y * p) := by
    have hid := joint_identity Aq s τ p B wp Q η
    have hres0 : 0 ≤ s * p ^ 2 * (τ * Q - η * Aq) * (wp * Q - η * B) := by
      have a1 : 0 ≤ τ * Q - η * Aq := by
        have : η * Aq ≤ η * M := mul_le_mul_of_nonneg_left hAM hη0
        have : η * M ≤ τ * Q := by rw [hη, hQ]; linarith
        linarith
      have a2 : 0 ≤ wp * Q - η * B := by
        have : wp * Q - η * B = wp * (1 + U * (wb - B)) := by rw [hQ, hη]; ring
        rw [this]; exact mul_nonneg hwp (by have := mul_nonneg hU0 (sub_nonneg.2 hBw); linarith)
      have : 0 ≤ s * p ^ 2 := mul_nonneg hs.le (sq_nonneg _)
      exact mul_nonneg (mul_nonneg this a1) a2
    have e1 : κ - 1 = Aq * s - τ * p := by rw [hκ]; linarith [hAs]
    have e2 : W = B * s - wp * p := rfl
    have e3 : Ka - 1 = Aq * s := hAs.symm
    rw [e1, e2, e3, hY]
    have hm : s * ((Aq * s - τ * p) * (B * s - wp * p) * Q ^ 2) ≥
        s * (den * (Aq * s * B * s * Q - s * (Aq * wp * Q + τ * B * Q - η * Aq * B) * p)) := by
      have : s * (den * (Aq * s * B * s * Q - s * (Aq * wp * Q + τ * B * Q - η * Aq * B) * p)) =
          (Q * s - η * p) * (Aq * s * B * s * Q - s * (Aq * wp * Q + τ * B * Q - η * Aq * B) * p) := by
        rw [← hdens]; ring
      rw [this]; linarith
    exact le_of_mul_le_mul_left hm hs
  have hεW : D * ((Ka - 1) * B * s * Q - s * Y * p) / (2 * Q ^ 2) ≤ ε * W := by
    have h1 : ε * W = D * ((κ - 1) * W * Q ^ 2) / (2 * Q ^ 2 * den) := by rw [hε]; field_simp
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hkey hD0
    have e : D * ((Ka - 1) * B * s * Q - s * Y * p) * (2 * Q ^ 2 * den) =
        2 * Q ^ 2 * (D * (den * ((Ka - 1) * B * s * Q - s * Y * p))) := by ring
    have e2 : D * ((κ - 1) * W * Q ^ 2) * (2 * Q ^ 2) = 2 * Q ^ 2 * (D * ((κ - 1) * W * Q ^ 2)) := by
      ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hX : c * p + qv ≤ Ka - C := by
    have hE2 : 0 ≤ 2 - Eb := by linarith
    have hfQ : f ≤ 1 / (2 * Q) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hgQ : 1 / (2 * Q) ≤ g := by rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : (2 - Eb) * ε * W ≤ (2 * ε - ε ^ 2) * W := by
      apply mul_le_mul_of_nonneg_right _ hW0
      have : ε * ε ≤ Eb * ε := mul_le_mul_of_nonneg_right hεE hε0
      have e : (2 - Eb) * ε = 2 * ε - Eb * ε := by ring
      have e2 : ε ^ 2 = ε * ε := by ring
      linarith
    have h2 : (2 - Eb) * (D * ((Ka - 1) * B * s * Q - s * Y * p) / (2 * Q ^ 2)) ≤
        (2 - Eb) * ε * W := by
      have := mul_le_mul_of_nonneg_left hεW hE2
      linarith
    have e3 : (2 - Eb) * (D * ((Ka - 1) * B * s * Q - s * Y * p) / (2 * Q ^ 2)) =
        (2 - Eb) * (1 / (2 * Q)) * D * (Ka - 1) * B * s -
          (2 - Eb) * ((D * s) * Y / (2 * Q ^ 2)) * p := by field_simp
    have h4 : qv ≤ (2 - Eb) * (1 / (2 * Q)) * D * (Ka - 1) * B * s := by
      rw [hqdef]
      have hK0 : 0 ≤ Ka - 1 := by linarith
      have : (2 - Eb) * f ≤ (2 - Eb) * (1 / (2 * Q)) := mul_le_mul_of_nonneg_left hfQ hE2
      have hrest : 0 ≤ β1 / n * (Ka - 1) * B * s := by positivity
      have e : (2 - Eb) * f * (β1 / n) * (Ka - 1) * B * s = (2 - Eb) * f * (β1 / n * (Ka - 1) * B * s) := by
        ring
      have e' : (2 - Eb) * (1 / (2 * Q)) * D * (Ka - 1) * B * s =
          (2 - Eb) * (1 / (2 * Q)) * (β1 / n * (Ka - 1) * B * s) := by rw [hDdef]; ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_right this hrest
    have h5 : (D * s) * Y / (2 * Q ^ 2) ≤ g * U * max 0 X' := by
      have a1 : (D * s) * Y ≤ U * Y := mul_le_mul_of_nonneg_right hDs hY0
      have a2 : U * Y ≤ U * (Q * max 0 X') := mul_le_mul_of_nonneg_left hYX hU0
      have a3 : (D * s) * Y / (2 * Q ^ 2) ≤ U * (Q * max 0 X') / (2 * Q ^ 2) :=
        div_le_div_of_nonneg_right (a1.trans a2) (by positivity)
      have a4 : U * (Q * max 0 X') / (2 * Q ^ 2) = (1 / (2 * Q)) * U * max 0 X' := by field_simp
      have a5 : (1 / (2 * Q)) * U * max 0 X' ≤ g * U * max 0 X' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgQ hU0) (le_max_left _ _)
      linarith
    have h6 : (2 - Eb) * ((D * s) * Y / (2 * Q ^ 2)) * p ≤ (2 - Eb) * (g * U * max 0 X') * p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hE2) hp0
    have hKC : Ka - C = τ * p + (2 * ε - ε ^ 2) * W := by rw [hC, hκ]; ring
    rw [hKC, hcdef]
    have e5 : (τ - (2 - Eb) * g * U * max 0 X') * p = τ * p - (2 - Eb) * (g * U * max 0 X') * p := by
      ring
    rw [e5]
    linarith
  have hqv0 : 0 ≤ qv := by
    rw [hqdef]
    have a1 : 0 ≤ (2 - Eb) * f := mul_nonneg (by linarith) hf0
    have a3 : 0 ≤ Ka - 1 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1 hD0) a3) hB) hs.le
  have hgain := curvedGain_ge hK1 hc hqv0 hp0 hX
  refine ⟨hK1, hβ0, κ, C, ε, v', by linarith, hcap, hε0, hε1, hv0, hvf, hC1, hCK, hshift,
    hpay, hspend.trans (mul_le_mul_of_nonneg_left hgain hn.le)⟩

end PoissonReserve.Paper1
