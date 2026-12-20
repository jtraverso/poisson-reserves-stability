module

public import PoissonReserve.Paper1.CreditBudget

/-!
# P3: the root bonus lower bound (R039 §2)

With `x = 1/s`, `t = n/s`, `h, e` nonincreasing and nonnegative on `[0, L]`, `F(z) = ∫₀ᶻ h`,
`A x ≤ L ≤ (A+1) x`, `x ≤ v` and `L ≤ t`, the backward recurrences
`β_k = β_{k+1} + e(k x)(n-k)/s²`, `α_a = α_{a+1} + c h(a x) β_{a+1}` give

`α₀ / s ≥ c ∫₀ᴸ (t - z) e(z) (F(z) - x h(max 0 (z - v))) dz`   (`bonus_lower`).

The proof is the one of R039 §2: the bracket `x Σ_{a<k} h(a x)` is at least `F(k x)`
(left-endpoint sum, `integral_le_left_sum`); on each cell `[k x, min((k+1) x, L)]` the integrand is
at most `(t - k x) e(k x) F(k x)` (`cell_bound`); the cells have length at most `x`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1

/-- Left-endpoint sums of a nonincreasing function dominate its integral. -/
theorem integral_le_left_sum (h : ℝ → ℝ) (L x : ℝ) (k : ℕ) (hx : 0 < x) (hkx : (k : ℝ) * x ≤ L)
    (hh : AntitoneOn h (Icc 0 L)) :
    ∫ u in (0 : ℝ)..(k : ℝ) * x, h u ≤ x * ∑ a ∈ Finset.range k, h (a * x) := by
  set ψ : ℝ → ℝ := fun y => h (x * y) with hψ
  have hmono : AntitoneOn ψ (Icc (0 : ℝ) (0 + k)) := by
    intro a ha b hb hab
    simp only [zero_add, mem_Icc] at ha hb
    refine hh ⟨mul_nonneg hx.le ha.1, ?_⟩ ⟨mul_nonneg hx.le hb.1, ?_⟩ (by nlinarith)
    · nlinarith
    · nlinarith
  have hsum := hmono.integral_le_sum
  simp only [zero_add] at hsum
  have hint : ∫ y in (0 : ℝ)..(k : ℝ), ψ y = x⁻¹ * ∫ u in (0 : ℝ)..x * k, h u := by
    rw [hψ, intervalIntegral.integral_comp_mul_left (fun y => h y) hx.ne', mul_zero,
      smul_eq_mul]
  have hterm : ∀ a ∈ Finset.range k, h (a * x) = ψ (a : ℝ) := by
    intro a _; simp only [hψ]; ring_nf
  rw [Finset.sum_congr rfl hterm, mul_comm (k : ℝ) x]
  calc ∫ u in (0 : ℝ)..x * k, h u = x * ∫ y in (0 : ℝ)..(k : ℝ), ψ y := by
        rw [hint, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
    _ ≤ x * ∑ a ∈ Finset.range k, ψ a := mul_le_mul_of_nonneg_left hsum hx.le

/-- The integrand of the bonus is at most its value at the left end of its cell. -/
theorem cell_bound (e h : ℝ → ℝ) (L x v t : ℝ) (k : ℕ) (hx : 0 < x) (hv : x ≤ v) (hLt : L ≤ t)
    (he : AntitoneOn e (Icc 0 L)) (hh : AntitoneOn h (Icc 0 L))
    (he0 : ∀ u ∈ Icc 0 L, 0 ≤ e u) (hh0 : ∀ u ∈ Icc 0 L, 0 ≤ h u)
    (z : ℝ) (hz1 : (k : ℝ) * x ≤ z) (hz2 : z ≤ (k : ℝ) * x + x) (hzL : z ≤ L) :
    (t - z) * e z * ((∫ u in (0 : ℝ)..z, h u) - x * h (max 0 (z - v)))
      ≤ (t - k * x) * e (k * x) * ∫ u in (0 : ℝ)..(k : ℝ) * x, h u := by
  have hk0 : 0 ≤ (k : ℝ) * x := by positivity
  have hkL : (k : ℝ) * x ≤ L := hz1.trans hzL
  have hL0 : 0 ≤ L := hk0.trans hkL
  have hz0 : 0 ≤ z := hk0.trans hz1
  have hii : IntervalIntegrable h volume 0 L :=
    (hh.mono (by rw [uIcc_of_le hL0])).intervalIntegrable
  have hi1 : IntervalIntegrable h volume 0 ((k : ℝ) * x) := by
    refine hii.mono_set ?_
    rw [uIcc_of_le hk0, uIcc_of_le hL0]; exact Icc_subset_Icc le_rfl hkL
  have hi2 : IntervalIntegrable h volume ((k : ℝ) * x) z := by
    refine hii.mono_set ?_
    rw [uIcc_of_le hz1, uIcc_of_le hL0]; exact Icc_subset_Icc hk0 hzL
  have hsplit : ∫ u in (0 : ℝ)..z, h u
      = (∫ u in (0 : ℝ)..(k : ℝ) * x, h u) + ∫ u in (k : ℝ) * x..z, h u :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have htail : ∫ u in (k : ℝ) * x..z, h u ≤ (z - k * x) * h (k * x) := by
    have := intervalIntegral.integral_mono_on hz1 hi2 intervalIntegrable_const
      (fun u hu => hh ⟨hk0, hkL⟩ ⟨hk0.trans hu.1, hu.2.trans hzL⟩ hu.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  have hmax : h (k * x) ≤ h (max 0 (z - v)) := by
    refine hh ⟨le_max_left _ _, max_le hL0 (by linarith)⟩ ⟨hk0, hkL⟩ (max_le hk0 (by linarith))
  have hhk : 0 ≤ h (k * x) := hh0 _ ⟨hk0, hkL⟩
  have hbr : (∫ u in (0 : ℝ)..z, h u) - x * h (max 0 (z - v))
      ≤ ∫ u in (0 : ℝ)..(k : ℝ) * x, h u := by
    rw [hsplit]
    have : (z - k * x) * h (k * x) ≤ x * h (max 0 (z - v)) :=
      calc (z - k * x) * h (k * x) ≤ x * h (k * x) :=
            mul_le_mul_of_nonneg_right (by linarith) hhk
        _ ≤ x * h (max 0 (z - v)) := mul_le_mul_of_nonneg_left hmax hx.le
    linarith
  have hF0 : 0 ≤ ∫ u in (0 : ℝ)..(k : ℝ) * x, h u :=
    intervalIntegral.integral_nonneg hk0 (fun u hu => hh0 u ⟨hu.1, hu.2.trans hkL⟩)
  have hez : 0 ≤ e z := he0 z ⟨hz0, hzL⟩
  have hek : e z ≤ e (k * x) := he ⟨hk0, hkL⟩ ⟨hz0, hzL⟩ hz1
  have htz : 0 ≤ t - z := by linarith
  have htk : t - z ≤ t - k * x := by linarith
  have hR : 0 ≤ (t - k * x) * e (k * x) * ∫ u in (0 : ℝ)..(k : ℝ) * x, h u :=
    mul_nonneg (mul_nonneg (htz.trans htk) (hez.trans hek)) hF0
  by_cases hB : (∫ u in (0 : ℝ)..z, h u) - x * h (max 0 (z - v)) ≤ 0
  · have : (t - z) * e z * ((∫ u in (0 : ℝ)..z, h u) - x * h (max 0 (z - v))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htz hez) hB
    linarith
  · push Not at hB
    exact mul_le_mul (mul_le_mul htk hek hez (htz.trans htk)) hbr hB.le
      (mul_nonneg (htz.trans htk) (hez.trans hek))

/-- **Quadrature of the bonus** (R039 §2): the integral is below the discrete double sum. -/
theorem bonus_integral_le (e h : ℝ → ℝ) (L x v t : ℝ) (A : ℕ) (hx : 0 < x) (hv : x ≤ v)
    (hLt : L ≤ t) (hAL : (A : ℝ) * x ≤ L) (hLA : L ≤ ((A : ℝ) + 1) * x)
    (he : AntitoneOn e (Icc 0 L)) (hh : AntitoneOn h (Icc 0 L))
    (he0 : ∀ u ∈ Icc 0 L, 0 ≤ e u) (hh0 : ∀ u ∈ Icc 0 L, 0 ≤ h u)
    (hG : IntervalIntegrable (fun z => (t - z) * e z *
      ((∫ u in (0 : ℝ)..z, h u) - x * h (max 0 (z - v)))) volume 0 L) :
    ∫ z in (0 : ℝ)..L, (t - z) * e z * ((∫ u in (0 : ℝ)..z, h u) - x * h (max 0 (z - v)))
      ≤ x * ∑ k ∈ Finset.Ioc 0 A,
          (t - k * x) * e (k * x) * (x * ∑ a ∈ Finset.range k, h (a * x)) := by
  set G : ℝ → ℝ := fun z => (t - z) * e z *
      ((∫ u in (0 : ℝ)..z, h u) - x * h (max 0 (z - v))) with hGdef
  have hL0 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ (A : ℝ) * x).trans hAL
  set c : ℕ → ℝ := fun k => min ((k : ℝ) * x) L with hc
  have hc0 : c 0 = 0 := by simp [hc, hL0]
  have hcA : c (A + 1) = L := by simp only [hc]; push_cast; exact min_eq_right hLA
  have hcmono : ∀ k, c k ≤ c (k + 1) := by
    intro k; simp only [hc]; push_cast
    exact min_le_min_right _ (by nlinarith)
  have hcsub : ∀ k, uIcc (c k) (c (k + 1)) ⊆ uIcc 0 L := by
    intro k
    rw [uIcc_of_le (hcmono k), uIcc_of_le hL0]
    exact Icc_subset_Icc (le_min (by positivity) hL0) (min_le_right _ _)
  have hint : ∀ k < A + 1, IntervalIntegrable G volume (c k) (c (k + 1)) :=
    fun k _ => hG.mono_set (hcsub k)
  set M : ℕ → ℝ := fun k => (t - k * x) * e (k * x) * ∫ u in (0 : ℝ)..(k : ℝ) * x, h u
    with hM
  have hpiece : ∀ k ∈ Finset.range (A + 1), ∫ z in c k..c (k + 1), G z ≤ x * M k := by
    intro k hk
    have hkA : k ≤ A := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hkx : (k : ℝ) * x ≤ L :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hkA) hx.le).trans hAL
    have hck : c k = (k : ℝ) * x := min_eq_left hkx
    have hk1 : c (k + 1) ≤ (k : ℝ) * x + x := by
      simp only [hc]; push_cast; exact (min_le_left _ _).trans (by ring_nf; rfl)
    have hk1L : c (k + 1) ≤ L := min_le_right _ _
    have hMk : 0 ≤ M k := by
      have := cell_bound e h L x v t k hx hv hLt he hh he0 hh0 _ le_rfl (by linarith) hkx
      have hF0 : 0 ≤ ∫ u in (0 : ℝ)..(k : ℝ) * x, h u :=
        intervalIntegral.integral_nonneg (by positivity)
          (fun u hu => hh0 u ⟨hu.1, hu.2.trans hkx⟩)
      exact mul_nonneg (mul_nonneg (by linarith) (he0 _ ⟨by positivity, hkx⟩)) hF0
    have hmono := intervalIntegral.integral_mono_on (hcmono k) (hint k (by omega))
      (intervalIntegrable_const (c := M k))
      (fun z hz => cell_bound e h L x v t k hx hv hLt he hh he0 hh0 z
        (hck ▸ hz.1) (hz.2.trans hk1) (hz.2.trans hk1L))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    refine hmono.trans (mul_le_mul_of_nonneg_right ?_ hMk)
    rw [hck]; linarith
  have hsplit : ∫ z in (0 : ℝ)..L, G z = ∑ k ∈ Finset.range (A + 1), ∫ z in c k..c (k + 1), G z := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, hc0, hcA]
  rw [hsplit]
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hx.le
  rw [Finset.sum_range_succ']
  have hM0 : M 0 = 0 := by simp [hM]
  rw [hM0, add_zero]
  have hIoc : Finset.Ioc 0 A = Finset.Ico (0 + 1) (A + 1) := by ext k; simp; omega
  rw [hIoc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right, Nat.sub_zero]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiA : i + 1 ≤ A := by have := Finset.mem_range.1 hi; omega
  have hix : ((i + 1 : ℕ) : ℝ) * x ≤ L :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hiA) hx.le).trans hAL
  have hcomm : 0 + 1 + i = i + 1 := by omega
  rw [hcomm]
  simp only [hM]
  have hfac : 0 ≤ (t - ((i + 1 : ℕ) : ℝ) * x) * e (((i + 1 : ℕ) : ℝ) * x) :=
    mul_nonneg (by linarith) (he0 _ ⟨by positivity, hix⟩)
  exact mul_le_mul_of_nonneg_left (integral_le_left_sum h L x (i + 1) hx hix hh) hfac

/-- Backward recurrences with zero end value telescope. -/
theorem backward_closed (α g : ℕ → ℝ) (A : ℕ) (hA : α (A + 1) = 0)
    (h : ∀ k ≤ A, α k = α (k + 1) + g k) :
    ∀ a ≤ A + 1, α a = ∑ i ∈ Finset.Ico a (A + 1), g i := by
  suffices H : ∀ d a, a + d = A + 1 → α a = ∑ i ∈ Finset.Ico a (A + 1), g i by
    intro a ha; exact H (A + 1 - a) a (by omega)
  intro d
  induction d with
  | zero => intro a ha; subst ha; simp [hA]
  | succ d ih =>
    intro a ha
    rw [h a (by omega), ih (a + 1) (by omega)]
    conv_rhs => rw [Finset.sum_eq_sum_Ico_succ_bot (show a < A + 1 by omega)]
    ring

/-- **The root bonus as a double sum** (the weighted recurrence of R038–R039). -/
theorem alpha_closed (α β ek hk : ℕ → ℝ) (n A : ℕ) (s c : ℝ)
    (hβA : β (A + 1) = 0)
    (hβ : ∀ k ≤ A, β k = β (k + 1) + ek k * ((n - k : ℕ) : ℝ) / s ^ 2)
    (hαA : α (A + 1) = 0) (hα : ∀ a ≤ A, α a = α (a + 1) + c * hk a * β (a + 1)) :
    α 0 = c / s ^ 2 * ∑ k ∈ Finset.Ioc 0 A,
      ((n - k : ℕ) : ℝ) * ek k * ∑ a ∈ Finset.range k, hk a := by
  rw [backward_closed α (fun a => c * hk a * β (a + 1)) A hαA hα 0 (by omega)]
  have hb : ∀ a ∈ Finset.Ico 0 (A + 1), c * hk a * β (a + 1)
      = ∑ k ∈ Finset.Ioc a A, c / s ^ 2 * (hk a * (((n - k : ℕ) : ℝ) * ek k)) := by
    intro a ha
    rw [beta_closed β ek n A s hβA hβ a (by have := Finset.mem_Ico.1 ha; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Finset.sum_congr rfl hb]
  rw [Finset.sum_comm' (t' := Finset.Ioc 0 A) (s' := fun k => Finset.range k)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · intro a k
    simp only [Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_range]
    omega

/-- **Root bonus lower bound** (R039 §2), with `x = 1/s`, `t = n/s`. -/
theorem bonus_lower (α β : ℕ → ℝ) (e h : ℝ → ℝ) (n A : ℕ) (s c L v : ℝ) (hs : 0 < s)
    (hc : 0 ≤ c) (hAn : A < n) (hv : s⁻¹ ≤ v) (hLt : L ≤ (n : ℝ) / s)
    (hAL : (A : ℝ) * s⁻¹ ≤ L) (hLA : L ≤ ((A : ℝ) + 1) * s⁻¹)
    (he : AntitoneOn e (Icc 0 L)) (hh : AntitoneOn h (Icc 0 L))
    (he0 : ∀ u ∈ Icc 0 L, 0 ≤ e u) (hh0 : ∀ u ∈ Icc 0 L, 0 ≤ h u)
    (hG : IntervalIntegrable (fun z => ((n : ℝ) / s - z) * e z *
      ((∫ u in (0 : ℝ)..z, h u) - s⁻¹ * h (max 0 (z - v)))) volume 0 L)
    (hβA : β (A + 1) = 0)
    (hβ : ∀ k ≤ A, β k = β (k + 1) + e (k * s⁻¹) * ((n - k : ℕ) : ℝ) / s ^ 2)
    (hαA : α (A + 1) = 0)
    (hα : ∀ a ≤ A, α a = α (a + 1) + c * h (a * s⁻¹) * β (a + 1)) :
    c * ∫ z in (0 : ℝ)..L, ((n : ℝ) / s - z) * e z *
      ((∫ u in (0 : ℝ)..z, h u) - s⁻¹ * h (max 0 (z - v))) ≤ α 0 / s := by
  have hx : 0 < s⁻¹ := inv_pos.2 hs
  have hQ := bonus_integral_le e h L s⁻¹ v ((n : ℝ) / s) A hx hv hLt hAL hLA he hh he0 hh0 hG
  rw [alpha_closed α β (fun k => e (k * s⁻¹)) (fun a => h (a * s⁻¹)) n A s c hβA hβ hαA hα]
  have hid : c / s ^ 2 * ∑ k ∈ Finset.Ioc 0 A, ((n - k : ℕ) : ℝ) * e (k * s⁻¹)
        * ∑ a ∈ Finset.range k, h (a * s⁻¹)
      = s * (c * (s⁻¹ * ∑ k ∈ Finset.Ioc 0 A, ((n : ℝ) / s - k * s⁻¹) * e (k * s⁻¹)
        * (s⁻¹ * ∑ a ∈ Finset.range k, h (a * s⁻¹)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by have := (Finset.mem_Ioc.1 hk).2; omega
    rw [Nat.cast_sub hkn]
    field_simp
  rw [hid, mul_div_cancel_left₀ _ hs.ne']
  exact mul_le_mul_of_nonneg_left hQ hc

end PoissonReserve.Paper1
