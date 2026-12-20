module

public import PoissonReserve.Paper1.AdaptiveSpend
public import PoissonReserve.Paper1.CreditBonus

/-!
# P3: the local tail budget of the adaptive reader (09172)

With `T` nonincreasing and nonnegative on `[0, L]`, `L < T_c`, `t = n/s ≤ T_c` (the time cap of a band) and the backward
recurrence `β_k = β_{k+1} + e_k (n-k)/s²` with `e_k ≤ T(k/s)`, at every depth `a` with
`l ≤ a/s` (`l` the left end of the cell),

`β_{a+1} s / (n - a) ≤ U = (1/(T_c - l)) ∫_l^L (T_c - z) T(z) dz`     (`adaptive_budget`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1

/-- Right-endpoint sums started at depth `a`. -/
theorem right_sum_from_le_integral (φ : ℝ → ℝ) (L x : ℝ) (a A : ℕ) (hx : 0 < x)
    (hφ : AntitoneOn φ (Icc 0 L)) (hφ0 : ∀ u ∈ Icc 0 L, 0 ≤ φ u) (haA : a ≤ A)
    (hAx : (A : ℝ) * x ≤ L) :
    x * ∑ k ∈ Finset.Ioc a A, φ (k * x) ≤ ∫ u in (a : ℝ) * x..L, φ u := by
  have hax : 0 ≤ (a : ℝ) * x := by positivity
  have haL : (a : ℝ) * x ≤ L :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast haA) hx.le).trans hAx
  set ψ : ℝ → ℝ := fun y => φ ((a : ℝ) * x + y) with hψ
  have hψm : AntitoneOn ψ (Icc 0 (L - a * x)) := by
    intro y hy z hz hyz
    simp only [mem_Icc] at hy hz
    exact hφ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hψ0 : ∀ y ∈ Icc 0 (L - a * x), 0 ≤ ψ y := fun y hy => by
    simp only [mem_Icc] at hy
    exact hφ0 _ ⟨by linarith, by linarith⟩
  have hAa : ((A - a : ℕ) : ℝ) * x ≤ L - a * x := by
    rw [Nat.cast_sub haA]; nlinarith
  have hR := right_sum_le_integral ψ (L - a * x) x (A - a) (by linarith) hψm hψ0 hx hAa
  have hint : ∫ y in (0 : ℝ)..L - a * x, ψ y = ∫ u in (a : ℝ) * x..L, φ u := by
    rw [hψ, intervalIntegral.integral_comp_add_left (fun u => φ u)]
    congr 1 <;> ring
  rw [← hint]
  refine le_of_eq_of_le ?_ hR
  congr 1
  have hIoc : Finset.Ioc a A = Finset.Ico (a + 1) (A + 1) := by ext k; simp
  rw [hIoc, Finset.sum_Ico_eq_sum_range, show A + 1 - (a + 1) = A - a by omega]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hψ]; congr 1; push_cast; ring

/-- The tail average `(1/(Tc-u)) ∫_u^L (Tc-z) T(z) dz` does not increase with `u`. -/
theorem tail_avg_mono (T : ℝ → ℝ) (Tc L l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (huL : u ≤ L)
    (hL2 : L < Tc) (hT : AntitoneOn T (Icc 0 L)) (hT0 : ∀ z ∈ Icc 0 L, 0 ≤ T z) :
    (∫ z in u..L, (Tc - z) * T z) / (Tc - u) ≤ (∫ z in l..L, (Tc - z) * T z) / (Tc - l) := by
  set φ : ℝ → ℝ := fun z => (Tc - z) * T z with hφ
  have hφm : AntitoneOn φ (Icc 0 L) := by
    intro a ha b hb hab
    simp only [hφ]
    exact mul_le_mul (by linarith) (hT ha hb hab) (hT0 b hb) (by linarith [ha.2])
  have hint : ∀ c d, 0 ≤ c → c ≤ d → d ≤ L → IntervalIntegrable φ volume c d := by
    intro c d hc hcd hdL
    exact (hφm.mono (by rw [uIcc_of_le hcd]; exact Icc_subset_Icc hc hdL)).intervalIntegrable
  have hsplit : ∫ z in l..L, φ z = (∫ z in l..u, φ z) + ∫ z in u..L, φ z :=
    (intervalIntegral.integral_add_adjacent_intervals (hint l u hl hlu huL)
      (hint u L (hl.trans hlu) huL le_rfl)).symm
  have hu0 : 0 ≤ u := hl.trans hlu
  have hup : ∫ z in u..L, φ z ≤ (L - u) * φ u := by
    have := intervalIntegral.integral_mono_on huL (hint u L hu0 huL le_rfl)
      intervalIntegrable_const (fun z hz => hφm ⟨hu0, huL⟩ ⟨hu0.trans hz.1, hz.2⟩ hz.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  have hlow : (u - l) * φ u ≤ ∫ z in l..u, φ z := by
    have := intervalIntegral.integral_mono_on hlu intervalIntegrable_const
      (hint l u hl hlu huL)
      (fun z hz => hφm ⟨hl.trans hz.1, hz.2.trans huL⟩ ⟨hu0, huL⟩ hz.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  have hφu : 0 ≤ φ u := mul_nonneg (by linarith) (hT0 u ⟨hu0, huL⟩)
  have hkey : (u - l) * ∫ z in u..L, φ z ≤ (Tc - u) * ∫ z in l..u, φ z := by
    calc (u - l) * ∫ z in u..L, φ z ≤ (u - l) * ((L - u) * φ u) :=
          mul_le_mul_of_nonneg_left hup (by linarith)
      _ ≤ (u - l) * ((Tc - u) * φ u) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right (by linarith) hφu
      _ = (Tc - u) * ((u - l) * φ u) := by ring
      _ ≤ (Tc - u) * ∫ z in l..u, φ z := mul_le_mul_of_nonneg_left hlow (by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith), hsplit]
  nlinarith

/-- **Local tail budget** (09172): `D s ≤ U_i` at every depth of the cell. -/
theorem adaptive_budget (β e : ℕ → ℝ) (T : ℝ → ℝ) (n A a : ℕ) (s Tc L l : ℝ) (hs : 0 < s)
    (hL2 : L < Tc) (hAL : (A : ℝ) ≤ L * s) (haA : a ≤ A) (hAn : A < n)
    (hn2 : (n : ℝ) ≤ Tc * s) (hl : 0 ≤ l) (hla : l ≤ a / s)
    (hT : AntitoneOn T (Icc 0 L)) (hT0 : ∀ z ∈ Icc 0 L, 0 ≤ T z)
    (he0 : ∀ k ∈ Finset.Ioc 0 A, 0 ≤ e k) (heT : ∀ k ∈ Finset.Ioc 0 A, e k ≤ T (k * s⁻¹))
    (hβA : β (A + 1) = 0)
    (hβ : ∀ k ≤ A, β k = β (k + 1) + e k * ((n - k : ℕ) : ℝ) / s ^ 2) :
    β (a + 1) * s / ((n - a : ℕ) : ℝ) ≤ (∫ z in l..L, (Tc - z) * T z) / (Tc - l) := by
  have hx : 0 < s⁻¹ := inv_pos.2 hs
  have han : a < n := lt_of_le_of_lt haA hAn
  have hna : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt han
  have hAx : (A : ℝ) * s⁻¹ ≤ L := by rw [← div_eq_mul_inv, div_le_iff₀ hs]; exact hAL
  have hu : (a : ℝ) * s⁻¹ ≤ L :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast haA) hx.le).trans hAx
  have hu0 : 0 ≤ (a : ℝ) * s⁻¹ := by positivity
  have hlu : l ≤ (a : ℝ) * s⁻¹ := by rwa [← div_eq_mul_inv]
  set φ : ℝ → ℝ := fun z => (Tc - z) * T z with hφ
  have hφm : AntitoneOn φ (Icc 0 L) := by
    intro p hp q hq hpq
    simp only [hφ]
    exact mul_le_mul (by linarith) (hT hp hq hpq) (hT0 q hq) (by linarith [hp.2])
  have hφ0 : ∀ z ∈ Icc 0 L, 0 ≤ φ z := fun z hz => mul_nonneg (by linarith [hz.2]) (hT0 z hz)
  have hsum := right_sum_from_le_integral φ L s⁻¹ a A hx hφm hφ0 haA hAx
  have hmono := tail_avg_mono T Tc L l ((a : ℝ) * s⁻¹) hl hlu hu hL2 hT hT0
  have h2u : 0 < Tc - (a : ℝ) * s⁻¹ := by linarith
  rw [beta_closed β e n A s hβA hβ a haA]
  -- termwise comparison
  have hterm : ∀ k ∈ Finset.Ioc a A, e k * ((n - k : ℕ) : ℝ) / s ^ 2 * s / ((n - a : ℕ) : ℝ) ≤
      s⁻¹ * φ (k * s⁻¹) / (Tc - (a : ℝ) * s⁻¹) := by
    intro k hk
    have hk' := Finset.mem_Ioc.1 hk
    have hk0 : k ∈ Finset.Ioc 0 A := Finset.mem_Ioc.2 ⟨by omega, hk'.2⟩
    have hkn : k ≤ n := by omega
    have hek := he0 k hk0
    have heTk := heT k hk0
    have hkx : (k : ℝ) * s⁻¹ ≤ L :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk'.2) hx.le).trans hAx
    have hT0k := hT0 _ ⟨by positivity, hkx⟩
    rw [Nat.cast_sub hkn, Nat.cast_sub han.le]
    rw [Nat.cast_sub han.le] at hna
    have hak : (a : ℝ) ≤ k := by exact_mod_cast hk'.1.le
    have hnk : (0 : ℝ) ≤ n - k := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith
    -- (n - k)/(n - a) ≤ (Tc s - k)/(Tc s - a)
    have hratio : ((n : ℝ) - k) / (n - a) ≤ (Tc * s - k) / (Tc * s - a) := by
      have h2sa : 0 < Tc * s - a := by
        have : (a : ℝ) * s⁻¹ < Tc := by linarith
        rw [← div_eq_mul_inv, div_lt_iff₀ hs] at this; linarith
      rw [div_le_div_iff₀ hna h2sa]; nlinarith
    have hφk : φ (k * s⁻¹) = (Tc - k * s⁻¹) * T (k * s⁻¹) := rfl
    have hconv : s⁻¹ * φ (k * s⁻¹) / (Tc - (a : ℝ) * s⁻¹) =
        s⁻¹ * T (k * s⁻¹) * ((Tc * s - k) / (Tc * s - a)) := by
      rw [hφk]; field_simp
    rw [hconv]
    have hlhs : e k * ((n : ℝ) - k) / s ^ 2 * s / (n - a) =
        s⁻¹ * e k * (((n : ℝ) - k) / (n - a)) := by field_simp
    rw [hlhs]
    have hr0 : 0 ≤ ((n : ℝ) - k) / (n - a) := div_nonneg hnk hna.le
    calc s⁻¹ * e k * (((n : ℝ) - k) / (n - a)) ≤ s⁻¹ * T (k * s⁻¹) * (((n : ℝ) - k) / (n - a)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heTk hx.le) hr0
      _ ≤ s⁻¹ * T (k * s⁻¹) * ((Tc * s - k) / (Tc * s - a)) :=
          mul_le_mul_of_nonneg_left hratio (mul_nonneg hx.le hT0k)
  have hlhs : (∑ k ∈ Finset.Ioc a A, e k * ((n - k : ℕ) : ℝ) / s ^ 2) * s / ((n - a : ℕ) : ℝ) =
      ∑ k ∈ Finset.Ioc a A, e k * ((n - k : ℕ) : ℝ) / s ^ 2 * s / ((n - a : ℕ) : ℝ) := by
    rw [Finset.sum_mul, Finset.sum_div]
  rw [hlhs]
  calc ∑ k ∈ Finset.Ioc a A, e k * ((n - k : ℕ) : ℝ) / s ^ 2 * s / ((n - a : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.Ioc a A, s⁻¹ * φ (k * s⁻¹) / (Tc - (a : ℝ) * s⁻¹) := Finset.sum_le_sum hterm
    _ = (s⁻¹ * ∑ k ∈ Finset.Ioc a A, φ (k * s⁻¹)) / (Tc - (a : ℝ) * s⁻¹) := by
        rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ (∫ z in (a : ℝ) * s⁻¹..L, φ z) / (Tc - (a : ℝ) * s⁻¹) :=
        div_le_div_of_nonneg_right hsum h2u.le
    _ ≤ _ := hmono

end PoissonReserve.Paper1
