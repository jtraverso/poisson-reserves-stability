module

public import PoissonReserve.Paper1.CreditContraction

/-!
# P3: the weighted credit step of R036–R039

At depth `a ≤ A₀` with `p` pinned private edges, a recipe supplies

* a capacity `K_a - τ_a p` (certified prices with private credit `τ_a`),
* a feasible reserve of mass at least `R = (w₀ - w₁ a/s) s - w_p p ≥ 0`,
* `d_a K_a² ≤ s²`, `k s ≤ K_a - τ_a a`, `(k - 2E w₀ - 2f) s ≥ 1`,
* `ε_a = f s β_{a+1} / (n - a) ≤ E ≤ 1`.

With `C = K_a - τ_a p - (2ε - ε²) R`, the recurrences
`β_a = β_{a+1} + (τ_a - 2 w_p E) d_a (n-a)/s²`,
`α_a = α_{a+1} + (2 - E) f (w₀ - w₁ a/s) d_a β_{a+1}`
give a `CreditState` (`early_state`). Beyond the horizon the plain capacity suffices
(`late_state`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Beyond the horizon: no credit, no reserve. -/
theorem late_state (q : Finset E → ℝ) (P : Finset E) (K β α : ℕ → ℝ) (j : ℕ) (A : Finset E)
    (hK : 1 < K A.card) (hcap : Capacity q A (K A.card))
    (hβ : β A.card = 0) (hβ' : β (A.card + 1) = 0) (hα : α A.card = 0)
    (hα' : α (A.card + 1) = 0) : CreditState q P K β α j A := by
  refine ⟨hK, by rw [hβ'], K A.card, K A.card, 0, fun _ => 0, by linarith, hcap, le_rfl,
    by norm_num, fun _ => le_rfl, fun e _ => ?_, hK, le_rfl, by simp, by simp [hβ'], ?_⟩
  · simp only [mul_zero, Finset.sum_const_zero]
    unfold privInd; split_ifs <;> norm_num
  · simp [hβ, hβ', hα, hα']

/-- **Weighted credit step** (R038 §3, R039 §1). -/
theorem early_state (q : Finset E → ℝ) (P : Finset E) (K β α τ d : ℕ → ℝ) (j : ℕ)
    (A : Finset E) (hA : A.card + 2 ≤ j) (s w₀ w₁ wp f Ef k : ℝ)
    (hs : 0 < s) (hf : 0 < f) (hE1 : Ef ≤ 1) (hw₁ : 0 ≤ w₁) (hwp : 0 ≤ wp) (hw₀ : 0 ≤ w₀)
    (hβ0 : 0 ≤ β (A.card + 1))
    (hK0 : 0 < K A.card)
    (hκ : 0 < K A.card - τ A.card * (A ∩ P).card)
    (hcap : Capacity q A (K A.card - τ A.card * (A ∩ P).card))
    (hres : ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * v f) ≤ privInd P e) ∧
      (w₀ - w₁ * A.card / s) * s - wp * (A ∩ P).card ≤ ∑ e ∈ Aᶜ, v e)
    (hτ : 0 ≤ τ A.card) (hline : k * s ≤ K A.card - τ A.card * A.card)
    (hd0 : 0 ≤ d A.card) (hd : d A.card * K A.card ^ 2 ≤ s ^ 2)
    (hR : 0 ≤ (w₀ - w₁ * A.card / s) * s - wp * A.card)
    (hk : 1 ≤ (k - 2 * Ef * w₀ - 2 * f) * s)
    (hε : f * s * β (A.card + 1) / ((j - 1 - A.card : ℕ) : ℝ) ≤ Ef)
    (hβ : β A.card = β (A.card + 1) +
      (τ A.card - 2 * wp * Ef) * d A.card * ((j - 1 - A.card : ℕ) : ℝ) / s ^ 2)
    (hα : α A.card = α (A.card + 1) +
      (2 - Ef) * f * (w₀ - w₁ * A.card / s) * d A.card * β (A.card + 1)) :
    CreditState q P K β α j A := by
  obtain ⟨v, hv0, hvf, hvR⟩ := hres
  set a := A.card with ha
  set pA : ℝ := ((A ∩ P).card : ℝ) with hpA
  set n : ℝ := ((j - 1 - a : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast (by omega : 0 < j - 1 - a)
  have hpa : pA ≤ a := by
    rw [hpA]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hp0 : 0 ≤ pA := by rw [hpA]; positivity
  have ha0 : (0:ℝ) ≤ a := by positivity
  set W := w₀ - w₁ * a / s with hW
  set R := W * s - wp * pA with hRdef
  have hR0 : 0 ≤ R := by
    have : wp * pA ≤ wp * a := mul_le_mul_of_nonneg_left hpa hwp
    linarith
  have hRw : R ≤ w₀ * s := by
    have h1 : 0 ≤ w₁ * a / s * s := by positivity
    have h2 : 0 ≤ wp * pA := mul_nonneg hwp hp0
    have : W * s = w₀ * s - w₁ * a / s * s := by rw [hW]; ring
    linarith
  have hWs : 0 ≤ W * s := by have := mul_nonneg hwp hp0; linarith
  set ε := f * s * β (a + 1) / n with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hεn : ε * n = f * s * β (a + 1) := by rw [hεdef]; field_simp
  have hEf0 : 0 ≤ Ef := hε0.trans hε
  have hε1 : ε ≤ 1 := hε.trans hE1
  have hq0 : 0 ≤ 2 * ε - ε ^ 2 := by nlinarith
  have hq1 : 2 * ε - ε ^ 2 ≤ 2 * Ef := by nlinarith
  have hq2 : (2 - Ef) * ε ≤ 2 * ε - ε ^ 2 := by nlinarith
  set C := K a - τ a * pA - (2 * ε - ε ^ 2) * R with hC
  have hτp : τ a * pA ≤ τ a * a := mul_le_mul_of_nonneg_left hpa hτ
  have hqR : (2 * ε - ε ^ 2) * R ≤ 2 * Ef * (w₀ * s) := by
    calc (2 * ε - ε ^ 2) * R ≤ (2 * Ef) * R := mul_le_mul_of_nonneg_right hq1 hR0
      _ ≤ 2 * Ef * (w₀ * s) := mul_le_mul_of_nonneg_left hRw (by linarith)
  have hk' : 1 + 2 * f * s ≤ k * s - 2 * Ef * (w₀ * s) := by
    linarith [hk, show (k - 2 * Ef * w₀ - 2 * f) * s = k * s - 2 * Ef * (w₀ * s) - 2 * f * s by
      ring]
  have hC1 : 1 + 2 * f * s ≤ C := by rw [hC]; linarith
  have hfs : 0 < f * s := mul_pos hf hs
  have hCK : C ≤ K a := by
    have : 0 ≤ (2 * ε - ε ^ 2) * R := mul_nonneg hq0 hR0
    have : 0 ≤ τ a * pA := mul_nonneg hτ hp0
    linarith
  refine ⟨by linarith, hβ0, K a - τ a * pA, C, ε, v, hκ, hcap, hε0, hε1, hv0, hvf,
    by linarith, hCK, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hvR hq0
    rw [hC]; linarith
  · rw [mul_assoc, hεn]
    have := mul_le_mul_of_nonneg_right (show 2 * f * s ≤ C - 1 by linarith) hβ0
    linarith
  · -- spending
    have hKC : K a - C = τ a * pA + (2 * ε - ε ^ 2) * R := by rw [hC]; ring
    have hKC0 : 0 ≤ K a - C := by
      rw [hKC]; exact add_nonneg (mul_nonneg hτ hp0) (mul_nonneg hq0 hR0)
    have hds : d a / s ^ 2 ≤ 1 / K a ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hlow : n * (d a / s ^ 2) * (K a - C) ≤ n * ((K a - C) / K a ^ 2) := by
      rw [div_eq_mul_one_div (K a - C)]
      have := mul_le_mul_of_nonneg_left hds (mul_nonneg hn0.le hKC0)
      linarith
    have hRsplit : (2 - Ef) * ε * (W * s) - 2 * Ef * (wp * pA) ≤ (2 * ε - ε ^ 2) * R := by
      have h1 := mul_le_mul_of_nonneg_right hq2 hWs
      have h2 := mul_le_mul_of_nonneg_right hq1 (mul_nonneg hwp hp0)
      have : (2 * ε - ε ^ 2) * R = (2 * ε - ε ^ 2) * (W * s) - (2 * ε - ε ^ 2) * (wp * pA) := by
        rw [hRdef]; ring
      linarith
    have hnd : 0 ≤ n * (d a / s ^ 2) := by positivity
    have hmain : n * (d a / s ^ 2) * ((τ a - 2 * wp * Ef) * pA + (2 - Ef) * ε * (W * s)) ≤
        n * (d a / s ^ 2) * (K a - C) := by
      apply mul_le_mul_of_nonneg_left _ hnd
      rw [hKC]; linarith
    have hid : (β a - β (a + 1)) * pA + (α a - α (a + 1)) =
        n * (d a / s ^ 2) * ((τ a - 2 * wp * Ef) * pA + (2 - Ef) * ε * (W * s)) := by
      rw [hβ, hα]
      have hs2 : s ^ 2 ≠ 0 := by positivity
      have : (2 - Ef) * f * W * d a * β (a + 1) =
          n * (d a / s ^ 2) * ((2 - Ef) * ε * (W * s)) := by
        rw [hεdef]; field_simp
      rw [hW] at this ⊢
      rw [show n * (d a / s ^ 2) * ((τ a - 2 * wp * Ef) * pA + (2 - Ef) * ε * ((w₀ - w₁ * ↑a / s) * s))
          = n * (d a / s ^ 2) * ((τ a - 2 * wp * Ef) * pA) +
            n * (d a / s ^ 2) * ((2 - Ef) * ε * ((w₀ - w₁ * ↑a / s) * s)) by ring, ← this]
      field_simp
      ring
    rw [hid]
    linarith

end PoissonReserve.Paper1
