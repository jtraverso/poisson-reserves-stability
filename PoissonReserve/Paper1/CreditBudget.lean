module

public import PoissonReserve.Paper1.CreditSchedule
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# P3: the integrated precommitment budget `ε_a ≤ E` (R039 §1)

For a nonincreasing nonnegative step function `φ = τ·d` on `[0, L]` the right-endpoint sum
`x Σ_{k=1}^{A} φ(k x)` is at most `U = ∫₀ᴸ φ` when `A x ≤ L` (`right_sum_le_integral`), and the
integral of a step function is the finite sum the reader evaluates (`step_integral`).

The backward recurrence `β_a = β_{a+1} + e_a (n-a)/s²`, `β_{A+1} = 0`, has the closed form
`β_{a+1} = s⁻² Σ_{k=a+1}^{A} (n-k) e_k` (`beta_closed`), hence
`ε_a = f s β_{a+1}/(n-a) ≤ (f/s) Σ_{k=1}^{A} e_k ≤ f U = E` (`eps_le_budget`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1

/-- Right-endpoint sums of a nonincreasing nonnegative function are below its integral. -/
theorem right_sum_le_integral (φ : ℝ → ℝ) (L x : ℝ) (A : ℕ) (hL : 0 ≤ L)
    (hφ : AntitoneOn φ (Icc 0 L)) (hφ0 : ∀ u ∈ Icc 0 L, 0 ≤ φ u) (hx : 0 < x)
    (hAx : (A : ℝ) * x ≤ L) :
    x * ∑ k ∈ Finset.range A, φ ((k + 1 : ℕ) * x) ≤ ∫ u in (0 : ℝ)..L, φ u := by
  set ψ : ℝ → ℝ := fun y => φ (x * y) with hψ
  have hAx' : x * (A : ℝ) ≤ L := by linarith [mul_comm x (A : ℝ)]
  have hmono : AntitoneOn ψ (Icc (0 : ℝ) (0 + A)) := by
    intro a ha b hb hab
    simp only [zero_add, mem_Icc] at ha hb
    refine hφ ⟨mul_nonneg hx.le ha.1, ?_⟩ ⟨mul_nonneg hx.le hb.1, ?_⟩ (by nlinarith)
    · nlinarith
    · nlinarith
  have hsum := hmono.sum_le_integral
  simp only [zero_add] at hsum
  have hint : ∫ y in (0 : ℝ)..(A : ℝ), ψ y = x⁻¹ * ∫ u in (0 : ℝ)..x * A, φ u := by
    rw [hψ, intervalIntegral.integral_comp_mul_left (fun y => φ y) hx.ne', mul_zero,
      smul_eq_mul]
  have hii : IntervalIntegrable φ volume 0 L :=
    (hφ.mono (by rw [uIcc_of_le hL])).intervalIntegrable
  have hle : ∫ u in (0 : ℝ)..x * A, φ u ≤ ∫ u in (0 : ℝ)..L, φ u := by
    refine intervalIntegral.integral_mono_interval le_rfl (by positivity) hAx' ?_ hii
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun u hu => hφ0 u ⟨hu.1.le, hu.2⟩)
  have hterm : ∀ k ∈ Finset.range A, φ ((k + 1 : ℕ) * x) = ψ ((k : ℝ) + 1) := by
    intro k _; simp only [hψ]; push_cast; ring_nf
  rw [Finset.sum_congr rfl hterm]
  calc x * ∑ k ∈ Finset.range A, ψ ((k : ℝ) + 1)
      ≤ x * ∫ y in (0 : ℝ)..(A : ℝ), ψ y := by
        apply mul_le_mul_of_nonneg_left _ hx.le
        simpa [Nat.cast_add, Nat.cast_one] using hsum
    _ = ∫ u in (0 : ℝ)..x * A, φ u := by rw [hint, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
    _ ≤ _ := hle

/-- The integral of a step function on a finite partition, values on half-open cells
`(c_i, c_{i+1}]`, is the corresponding finite sum. -/
theorem step_integral (φ : ℝ → ℝ) (c v : ℕ → ℝ) (q : ℕ)
    (hc : ∀ i < q, c i ≤ c (i + 1))
    (hφ : ∀ i < q, ∀ u ∈ Ioc (c i) (c (i + 1)), φ u = v i) :
    ∫ u in c 0..c q, φ u = ∑ i ∈ Finset.range q, v i * (c (i + 1) - c i) := by
  have hcell : ∀ i < q, EqOn (fun _ => v i) φ (Set.uIoc (c i) (c (i + 1))) := by
    intro i hi u hu
    rw [uIoc_of_le (hc i hi)] at hu
    exact (hφ i hi u hu).symm
  have hint : ∀ i < q, IntervalIntegrable φ volume (c i) (c (i + 1)) := fun i hi =>
    (intervalIntegrable_congr (hcell i hi)).1 intervalIntegrable_const
  rw [← intervalIntegral.sum_integral_adjacent_intervals hint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [← intervalIntegral.integral_congr_ae (μ := volume) (f := fun _ => v i) (g := φ)
    (Filter.Eventually.of_forall fun u hu => hcell i hi' hu), intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

/-- Closed form of the backward recurrence `β_a = β_{a+1} + e_a (n - a)/s²`, `β_{A+1} = 0`. -/
theorem beta_closed (β e : ℕ → ℝ) (n A : ℕ) (s : ℝ) (hβA : β (A + 1) = 0)
    (hβ : ∀ k ≤ A, β k = β (k + 1) + e k * ((n - k : ℕ) : ℝ) / s ^ 2) :
    ∀ a ≤ A, β (a + 1) = ∑ k ∈ Finset.Ioc a A, e k * ((n - k : ℕ) : ℝ) / s ^ 2 := by
  suffices h : ∀ d a, a + d = A →
      β (a + 1) = ∑ k ∈ Finset.Ioc a A, e k * ((n - k : ℕ) : ℝ) / s ^ 2 by
    intro a ha; exact h (A - a) a (by omega)
  intro d
  induction d with
  | zero => intro a ha; subst ha; simp [hβA]
  | succ d ih =>
    intro a ha
    have h1 := ih (a + 1) (by omega)
    rw [hβ (a + 1) (by omega), h1, ← Finset.sum_Ioc_consecutive _ (Nat.le_succ a) (by omega : a + 1 ≤ A),
      Nat.Ioc_succ_singleton, Finset.sum_singleton]
    ring

/-- **The precommitment budget** (R039 §1): `ε_a = f s β_{a+1}/(n-a) ≤ (f/s) Σ_{k=1}^{A} e_k`. -/
theorem eps_le_sum (β e : ℕ → ℝ) (n A a : ℕ) (s f : ℝ) (hs : 0 < s) (hf : 0 ≤ f)
    (haA : a ≤ A) (han : a < n) (he : ∀ k ∈ Finset.Ioc 0 A, 0 ≤ e k)
    (hβA : β (A + 1) = 0)
    (hβ : ∀ k ≤ A, β k = β (k + 1) + e k * ((n - k : ℕ) : ℝ) / s ^ 2) :
    f * s * β (a + 1) / ((n - a : ℕ) : ℝ) ≤ f / s * ∑ k ∈ Finset.Ioc 0 A, e k := by
  rw [beta_closed β e n A s hβA hβ a haA]
  have hna : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt han
  have hsub : Finset.Ioc a A ⊆ Finset.Ioc 0 A := Finset.Ioc_subset_Ioc_left (Nat.zero_le a)
  have hstep : ∑ k ∈ Finset.Ioc a A, e k * ((n - k : ℕ) : ℝ) / s ^ 2
      ≤ ((n - a : ℕ) : ℝ) / s ^ 2 * ∑ k ∈ Finset.Ioc a A, e k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hek := he k (hsub hk)
    have hnk : ((n - k : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left (Finset.mem_Ioc.1 hk).1.le n
    rw [div_mul_eq_mul_div, mul_comm (((n - a : ℕ) : ℝ)) (e k)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnk hek) (by positivity)
  have hmono : ∑ k ∈ Finset.Ioc a A, e k ≤ ∑ k ∈ Finset.Ioc 0 A, e k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => he k hk
  have hS0 : 0 ≤ ∑ k ∈ Finset.Ioc a A, e k :=
    Finset.sum_nonneg fun k hk => he k (hsub hk)
  rw [div_le_iff₀ hna]
  calc f * s * ∑ k ∈ Finset.Ioc a A, e k * ((n - k : ℕ) : ℝ) / s ^ 2
      ≤ f * s * (((n - a : ℕ) : ℝ) / s ^ 2 * ∑ k ∈ Finset.Ioc a A, e k) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = f / s * (∑ k ∈ Finset.Ioc a A, e k) * ((n - a : ℕ) : ℝ) := by field_simp
    _ ≤ f / s * (∑ k ∈ Finset.Ioc 0 A, e k) * ((n - a : ℕ) : ℝ) := by
        gcongr

/-- **`ε_a ≤ E`** (R039 §1). `e_k = (τ_k - 2 w_p E) d_k ≤ φ(k/s)` with `φ` nonincreasing and
nonnegative on `[0,L]`, `A ≤ L s`; then `ε_a ≤ f ∫₀ᴸ φ`. -/
theorem eps_le_budget (β e : ℕ → ℝ) (φ : ℝ → ℝ) (n A a : ℕ) (s f L : ℝ) (hs : 0 < s)
    (hf : 0 ≤ f) (hL : 0 ≤ L) (hAL : (A : ℝ) ≤ L * s) (haA : a ≤ A) (han : a < n)
    (hφ : AntitoneOn φ (Icc 0 L)) (hφ0 : ∀ u ∈ Icc 0 L, 0 ≤ φ u)
    (he : ∀ k ∈ Finset.Ioc 0 A, 0 ≤ e k) (heφ : ∀ k ∈ Finset.Ioc 0 A, e k ≤ φ (k / s))
    (hβA : β (A + 1) = 0)
    (hβ : ∀ k ≤ A, β k = β (k + 1) + e k * ((n - k : ℕ) : ℝ) / s ^ 2) :
    f * s * β (a + 1) / ((n - a : ℕ) : ℝ) ≤ f * ∫ u in (0 : ℝ)..L, φ u := by
  refine (eps_le_sum β e n A a s f hs hf haA han he hβA hβ).trans ?_
  have hx : 0 < s⁻¹ := inv_pos.2 hs
  have hAx : (A : ℝ) * s⁻¹ ≤ L := by rw [← div_eq_mul_inv, div_le_iff₀ hs]; exact hAL
  have hR := right_sum_le_integral φ L s⁻¹ A hL hφ hφ0 hx hAx
  have hreidx : ∑ k ∈ Finset.Ioc 0 A, e k ≤ ∑ k ∈ Finset.range A, φ ((k + 1 : ℕ) * s⁻¹) := by
    have hIoc : Finset.Ioc 0 A = Finset.Ico (0 + 1) (A + 1) := by ext k; simp; omega
    rw [hIoc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : 0 + 1 + k ∈ Finset.Ioc 0 A := by
      simp only [Finset.mem_Ioc]; have := Finset.mem_range.1 hk; omega
    have := heφ _ hk'
    convert this using 2
    push_cast; ring
  calc f / s * ∑ k ∈ Finset.Ioc 0 A, e k
      ≤ f / s * ∑ k ∈ Finset.range A, φ ((k + 1 : ℕ) * s⁻¹) :=
        mul_le_mul_of_nonneg_left hreidx (by positivity)
    _ = f * (s⁻¹ * ∑ k ∈ Finset.range A, φ ((k + 1 : ℕ) * s⁻¹)) := by ring
    _ ≤ f * ∫ u in (0 : ℝ)..L, φ u := mul_le_mul_of_nonneg_left hR hf

end PoissonReserve.Paper1
