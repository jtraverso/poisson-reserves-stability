module

public import PoissonReserve.Paper1.ExamplesNumeric

@[expose] public section

/-!
# P10–P12 completed: minimizing degrees, rounded table values, strictness against Poisson

* **Minimizing degrees** (exact rational checks, kernel-evaluated over `ℚ` and cast to `ℝ`):
  - P10 (`SOBRECARGA-091755.md`): for `Pr(X_F ≥ 26)` the three profiles (atlas `g/48`, R020
    `1/(91·48)`, Poisson `0`) all attain their best factorial bound at `j = 16`
    (`overload_min_atlas`, `overload_min_r020`, `overload_min_poisson`), and the table entries are
    the minima rounded up to twelve decimals (`overload_table_*`).
  - P11 (`COMPOSICION-Y-CARGAS-PONDERADAS.md`): for two independent rescues and `ΣX ≥ 52`, the
    common-rate atlas bound is minimal at `j = 32` and the R020 bound at `j = 31`
    (`composition_min_atlas`, `composition_min_r020`); the integer profile `N = 524 + 524` is also
    minimal at `j = 32` (`composition_min_integer`).
* **Strictness** (P12, general): for `Λ > 0`, `0 ≤ γ`, `rγ ≤ 1`,
  `∑_{j ≤ r} Λ^j/j! C_j(γ) < e^Λ` (`profile_sum_lt_exp`); hence the weighted-load bound with reserve
  is strictly below the Poisson exponential bound (`FactorialReserve.weighted_load_lt_poisson`).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1

/-! ## Rational mirror of the overload bound -/

/-- `C_j(γ)` over `ℚ`. -/
def degQ (γ : ℚ) (j : ℕ) : ℚ := ∏ a ∈ range j, (1 - (a : ℚ) * γ)

/-- `Λ^j C_j(γ) / (k)_j` over `ℚ`. -/
def ovQ (Λ γ : ℚ) (k j : ℕ) : ℚ := Λ ^ j * degQ γ j / (k.descFactorial j : ℚ)

theorem ovQ_cast (Λ γ : ℚ) (k j : ℕ) :
    ((ovQ Λ γ k j : ℚ) : ℝ) = overloadBound (Λ : ℝ) (γ : ℝ) k j := by
  simp [ovQ, degQ, overloadBound, degreeProfile]

/-- Degree `j₀` minimizes `ovQ Λ γ k ·` over `j ≤ n` (Boolean check). -/
def minCheck (Λ γ : ℚ) (k n j₀ : ℕ) : Bool :=
  (List.range (n + 1)).all fun j => decide (ovQ Λ γ k j₀ ≤ ovQ Λ γ k j)

theorem minCheck_sound {Λ γ : ℚ} {k n j₀ : ℕ} (h : minCheck Λ γ k n j₀ = true) :
    ∀ j ≤ n, overloadBound (Λ : ℝ) (γ : ℝ) k j₀ ≤ overloadBound (Λ : ℝ) (γ : ℝ) k j := by
  intro j hj
  have hall := List.all_eq_true.mp h j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hq : ovQ Λ γ k j₀ ≤ ovQ Λ γ k j := of_decide_eq_true hall
  rw [← ovQ_cast, ← ovQ_cast]
  exact_mod_cast hq

/-! ## P10: the 26 degrees of the overload example -/

theorem minCheck_overload_atlas :
    minCheck (384425 / 36099) (18351 / 200000 / 48) 26 26 16 = true := by decide +kernel
theorem minCheck_overload_r020 :
    minCheck (384425 / 36099) (1 / 91 / 48) 26 26 16 = true := by decide +kernel
theorem minCheck_overload_poisson :
    minCheck (384425 / 36099) 0 26 26 16 = true := by decide +kernel

/-- **P10, atlas reserve:** the best factorial bound for `Pr(X_F ≥ 26)` is attained at `j = 16`. -/
theorem overload_min_atlas : ∀ j ≤ 26,
    overloadBound (384425 / 36099) (18351 / 200000 / 48) 26 16 ≤
      overloadBound (384425 / 36099) (18351 / 200000 / 48) 26 j := by
  have h := minCheck_sound minCheck_overload_atlas
  push_cast at h
  exact h

/-- **P10, R020 reserve `1/(91 s)`:** best degree `j = 16`. -/
theorem overload_min_r020 : ∀ j ≤ 26,
    overloadBound (384425 / 36099) (1 / 91 / 48) 26 16 ≤
      overloadBound (384425 / 36099) (1 / 91 / 48) 26 j := by
  have h := minCheck_sound minCheck_overload_r020
  push_cast at h
  exact h

/-- **P10, Poisson comparison (no reserve):** best degree `j = 16`. -/
theorem overload_min_poisson : ∀ j ≤ 26,
    overloadBound (384425 / 36099) 0 26 16 ≤ overloadBound (384425 / 36099) 0 26 j := by
  have h := minCheck_sound minCheck_overload_poisson
  push_cast at h
  exact h

theorem overload_bracket_atlas_q :
    (195248082 / 10 ^ 12 : ℚ) < ovQ (384425 / 36099) (18351 / 200000 / 48) 26 16 ∧
      ovQ (384425 / 36099) (18351 / 200000 / 48) 26 16 ≤ 195248083 / 10 ^ 12 := by decide +kernel
theorem overload_bracket_r020_q :
    (239475962 / 10 ^ 12 : ℚ) < ovQ (384425 / 36099) (1 / 91 / 48) 26 16 ∧
      ovQ (384425 / 36099) (1 / 91 / 48) 26 16 ≤ 239475963 / 10 ^ 12 := by decide +kernel
theorem overload_bracket_poisson_q :
    (246154189 / 10 ^ 12 : ℚ) < ovQ (384425 / 36099) 0 26 16 ∧
      ovQ (384425 / 36099) 0 26 16 ≤ 246154190 / 10 ^ 12 := by decide +kernel

/-- **P10 table.** Each entry is the minimum over the admissible degrees, rounded up to twelve
decimals: the minimum lies in `(x - 10⁻¹², x]` for the tabulated `x`. -/
theorem overload_table_atlas :
    195248082 / 10 ^ 12 < overloadBound (384425 / 36099) (18351 / 200000 / 48) 26 16 ∧
      overloadBound (384425 / 36099) (18351 / 200000 / 48) 26 16 ≤ 195248083 / 10 ^ 12 := by
  have h := overload_bracket_atlas_q
  have e := ovQ_cast (384425 / 36099) (18351 / 200000 / 48) 26 16
  push_cast at e
  rw [← e]
  have h1 := (Rat.cast_lt (K := ℝ)).mpr h.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h1 h2
  constructor <;> linarith

theorem overload_table_r020 :
    239475962 / 10 ^ 12 < overloadBound (384425 / 36099) (1 / 91 / 48) 26 16 ∧
      overloadBound (384425 / 36099) (1 / 91 / 48) 26 16 ≤ 239475963 / 10 ^ 12 := by
  have h := overload_bracket_r020_q
  have e := ovQ_cast (384425 / 36099) (1 / 91 / 48) 26 16
  push_cast at e
  rw [← e]
  have h1 := (Rat.cast_lt (K := ℝ)).mpr h.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h1 h2
  constructor <;> linarith

theorem overload_table_poisson :
    246154189 / 10 ^ 12 < overloadBound (384425 / 36099) 0 26 16 ∧
      overloadBound (384425 / 36099) 0 26 16 ≤ 246154190 / 10 ^ 12 := by
  have h := overload_bracket_poisson_q
  have e := ovQ_cast (384425 / 36099) 0 26 16
  push_cast at e
  rw [← e]
  have h1 := (Rat.cast_lt (K := ℝ)).mpr h.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h1 h2
  constructor <;> linarith

/-! ## P11: the 52 degrees of the composition example -/

theorem minCheck_composition_atlas :
    minCheck (2 * (384425 / 36099)) (18351 / 200000 / 96) 52 52 32 = true := by decide +kernel
theorem minCheck_composition_r020 :
    minCheck (2 * (384425 / 36099)) (1 / 91 / 96) 52 52 31 = true := by decide +kernel

/-- **P11, common rate with real capacities:** the minimum over the 52 degrees is at `j = 32`. -/
theorem composition_min_atlas : ∀ j ≤ 52,
    overloadBound (2 * (384425 / 36099)) (18351 / 200000 / 96) 52 32 ≤
      overloadBound (2 * (384425 / 36099)) (18351 / 200000 / 96) 52 j := by
  have h := minCheck_sound minCheck_composition_atlas
  push_cast at h
  exact h

/-- **P11, R020:** the minimum over the 52 degrees is at `j = 31`. -/
theorem composition_min_r020 : ∀ j ≤ 52,
    overloadBound (2 * (384425 / 36099)) (1 / 91 / 96) 52 31 ≤
      overloadBound (2 * (384425 / 36099)) (1 / 91 / 96) 52 j := by
  have h := minCheck_sound minCheck_composition_r020
  push_cast at h
  exact h

/-- Integer-capacity bound `ρ^j (N)_j / (k)_j` over `ℚ`. -/
def intQ (ρ : ℚ) (N k j : ℕ) : ℚ := ρ ^ j * (N.descFactorial j : ℚ) / (k.descFactorial j : ℚ)

theorem minCheck_composition_integer :
    (List.range 53).all (fun j => decide (intQ (2 * (384425 / 36099) / 1048) 1048 52 32 ≤
      intQ (2 * (384425 / 36099) / 1048) 1048 52 j)) = true := by decide +kernel

/-- **P11, integer capacities `N₁ = N₂ = 524`:** the minimum over the 52 degrees is at `j = 32`. -/
theorem composition_min_integer : ∀ j ≤ 52,
    (2 * (384425 / 36099) / 1048 : ℝ) ^ 32 * (Nat.descFactorial 1048 32 : ℝ) /
        (Nat.descFactorial 52 32 : ℝ) ≤
      (2 * (384425 / 36099) / 1048 : ℝ) ^ j * (Nat.descFactorial 1048 j : ℝ) /
        (Nat.descFactorial 52 j : ℝ) := by
  intro j hj
  have hall := List.all_eq_true.mp minCheck_composition_integer j
    (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hq := of_decide_eq_true hall
  have hc : ∀ i, ((intQ (2 * (384425 / 36099) / 1048) 1048 52 i : ℚ) : ℝ) =
      (2 * (384425 / 36099) / 1048 : ℝ) ^ i * (Nat.descFactorial 1048 i : ℝ) /
        (Nat.descFactorial 52 i : ℝ) := fun i => by
    simp [intQ]
  rw [← hc, ← hc]
  exact_mod_cast hq

/-! ## P12: strictness against the Poisson envelope -/

theorem degreeProfile_le_one {γ : ℝ} {j : ℕ} (hγ : 0 ≤ γ) (hjγ : ((j : ℝ) - 1) * γ ≤ 1) :
    0 ≤ degreeProfile γ j ∧ degreeProfile γ j ≤ 1 := by
  have hfac : ∀ a ∈ range j, 0 ≤ 1 - (a : ℝ) * γ ∧ 1 - (a : ℝ) * γ ≤ 1 := by
    intro a ha
    have ha' : (a : ℝ) ≤ (j : ℝ) - 1 := by
      have := mem_range.mp ha
      have : ((a + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast this
      push_cast at this; linarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ha' hγ]
    · nlinarith [mul_nonneg (Nat.cast_nonneg a) hγ]
  exact ⟨prod_nonneg fun a ha => (hfac a ha).1, Finset.prod_le_one₀ (fun a ha => (hfac a ha).1)
    (fun a ha => (hfac a ha).2)⟩

/-- **P12, strictness (general).** For `Λ > 0`, `γ ≥ 0` and `rγ ≤ 1`, the reserve sum is strictly
below `e^Λ`. -/
theorem profile_sum_lt_exp (Λ γ : ℝ) (hΛ : 0 < Λ) (r : ℕ) (hγ : 0 ≤ γ) (hrγ : (r : ℝ) * γ ≤ 1) :
    ∑ j ∈ range (r + 1), Λ ^ j / (j.factorial : ℝ) * degreeProfile γ j < Real.exp Λ := by
  have hterm : ∀ j ∈ range (r + 1), Λ ^ j / (j.factorial : ℝ) * degreeProfile γ j ≤
      Λ ^ j / (j.factorial : ℝ) := by
    intro j hj
    have hjr : (j : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h1 := (degreeProfile_le_one (j := j) hγ (by nlinarith)).2
    have h0 : 0 ≤ Λ ^ j / (j.factorial : ℝ) := by positivity
    nlinarith
  have hlast : 0 < Λ ^ (r + 1) / ((r + 1).factorial : ℝ) := by positivity
  calc ∑ j ∈ range (r + 1), Λ ^ j / (j.factorial : ℝ) * degreeProfile γ j
      ≤ ∑ j ∈ range (r + 1), Λ ^ j / (j.factorial : ℝ) := sum_le_sum hterm
    _ < ∑ j ∈ range (r + 1), Λ ^ j / (j.factorial : ℝ) + Λ ^ (r + 1) / ((r + 1).factorial : ℝ) := by
        linarith
    _ = ∑ j ∈ range (r + 2), Λ ^ j / (j.factorial : ℝ) := (sum_range_succ _ _).symm
    _ ≤ Real.exp Λ := Real.sum_le_exp_of_nonneg hΛ.le _

section Generic
variable {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω]

/-- **P12.** When `Λ(t) > 0`, the weighted-load bound keeping the factors `C_j(γ)` is strictly
smaller than the Poisson exponential bound `e^{-tb} e^{Λ(t)}`. -/
theorem FactorialReserve.weighted_load_lt_poisson {μ : Ω → ℝ} {M : Ω → Finset ι} {γ : ℝ} {r : ℕ}
    (h : FactorialReserve μ M γ r) (hγ : 0 ≤ γ) (hrγ : (r : ℝ) * γ ≤ 1) (c : ι → ℝ)
    (hc : ∀ e, 0 ≤ c e) (t : ℝ) (ht : 0 ≤ t) (b : ℝ) [DecidablePred fun ω => b ≤ ∑ e ∈ M ω, c e]
    (hΛ : 0 < lawIntensity μ M (expActivity c t)) :
    eventMass μ (fun ω => b ≤ ∑ e ∈ M ω, c e) ≤
        Real.exp (-(t * b)) * ∑ j ∈ range (r + 1),
          lawIntensity μ M (expActivity c t) ^ j / (j.factorial : ℝ) * degreeProfile γ j ∧
      Real.exp (-(t * b)) * ∑ j ∈ range (r + 1),
          lawIntensity μ M (expActivity c t) ^ j / (j.factorial : ℝ) * degreeProfile γ j <
        Real.exp (-(t * b)) * Real.exp (lawIntensity μ M (expActivity c t)) :=
  ⟨h.weighted_load c hc t ht b, mul_lt_mul_of_pos_left (profile_sum_lt_exp _ γ hΛ r hγ hrγ)
    (Real.exp_pos _)⟩

end Generic

end PoissonReserve.Paper1
