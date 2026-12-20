module

public import PoissonReserve.RedirectionOptimization
public import Mathlib.Algebra.BigOperators.Intervals


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

/-- Reflection pairs each profile factor with the factor at the opposite degree. -/
theorem degreeProfile_square_average (δ : ℝ) (j : ℕ)
    (hj : 2 ≤ j) (hδ : 0 ≤ δ) (hphysical : (j : ℝ) * δ ≤ 1) :
    degreeProfile δ j ^ 2 ≤ (1 - (j : ℝ) * δ / 2) ^ (2 * (j - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  push_cast at hphysical
  have hshift : degreeProfile δ (k + 1) =
      ∏ i ∈ Finset.range k, (1 - ((i : ℝ) + 1) * δ) := by
    unfold degreeProfile
    rw [Finset.prod_range_succ']
    simp
  have href := Finset.prod_range_reflect (fun i : ℕ => 1 - ((i : ℝ) + 1) * δ) k
  rw [hshift, pow_two]
  conv_lhs => arg 1; rw [← href]
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ Finset.range k, (1 - ((k : ℝ) + 1) * δ / 2) ^ 2 := by
      apply Finset.prod_le_prod₀
      · intro i hi
        have hi' : i < k := Finset.mem_range.mp hi
        have hleft : ((k - 1 - i : ℕ) : ℝ) + 1 = (k : ℝ) - i := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          ring
        rw [hleft]
        have hri : (i : ℝ) + 1 ≤ k + 1 := by exact_mod_cast (show i + 1 ≤ k + 1 by omega)
        have hrk : (k : ℝ) - i ≤ k + 1 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
        apply mul_nonneg <;> nlinarith
      · intro i hi
        have hi' : i < k := Finset.mem_range.mp hi
        have hleft : ((k - 1 - i : ℕ) : ℝ) + 1 = (k : ℝ) - i := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          ring
        rw [hleft]
        nlinarith [sq_nonneg (((k : ℝ) - i) * δ - ((i : ℝ) + 1) * δ)]
    _ = _ := by simp [← pow_mul]

/-- A root-free version of the AM--GM spending criterion. -/
theorem degreeProfile_square_spending (δ β2 : ℝ) (j : ℕ)
    (hj : 2 ≤ j) (hδ : 0 ≤ δ) (hphysical : (j : ℝ) * δ ≤ 1)
    (hβ : 1 - (j : ℝ) * δ / 2 ≤ β2) :
    degreeProfile δ j ^ 2 ≤ β2 ^ j := by
  have hb0 : 0 ≤ 1 - (j : ℝ) * δ / 2 := by linarith
  have hb1 : 1 - (j : ℝ) * δ / 2 ≤ 1 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hδ]
  calc
    _ ≤ (1 - (j : ℝ) * δ / 2) ^ (2 * (j - 1)) :=
      degreeProfile_square_average δ j hj hδ hphysical
    _ ≤ (1 - (j : ℝ) * δ / 2) ^ j :=
      pow_le_pow_of_le_one hb0 hb1 (by omega)
    _ ≤ β2 ^ j := pow_le_pow_left₀ hb0 hβ j

/-- The scalar loss test is fully algebraic and uses the actual marginal p. -/
theorem profile_squared_intensity_transfer (g0 g1 p L : ℝ) (j : ℕ)
    (hj : 2 ≤ j) (hg1 : 0 ≤ g1) (horder : g1 ≤ g0)
    (hphysical : (j : ℝ) * g0 ≤ 1) (hL : 0 < L)
    (hbudget : (1 - (j : ℝ) * (g0 - g1) / 2) * L ^ 2 ≤ p ^ 2) :
    L ^ (2 * j) * degreeProfile g0 j ^ 2 ≤
      p ^ (2 * j) * degreeProfile g1 j ^ 2 := by
  have hδ : 0 ≤ g0 - g1 := sub_nonneg.mpr horder
  have hphysδ : (j : ℝ) * (g0 - g1) ≤ 1 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hg1]
  have hp0 := degreeProfile_nonneg g0 j (by linarith) hphysical
  have hp1 := degreeProfile_nonneg g1 j hg1 (by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hδ])
  have hsplit := R016.profile_product_split g0 g1 j hg1 horder hphysical
  have hβ : 1 - (j : ℝ) * (g0 - g1) / 2 ≤ p ^ 2 / L ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hL)).mpr hbudget
  have hspend := degreeProfile_square_spending (g0 - g1) (p ^ 2 / L ^ 2) j
    hj hδ hphysδ hβ
  have hsq : degreeProfile g0 j ^ 2 ≤
      (p ^ 2 / L ^ 2) ^ j * degreeProfile g1 j ^ 2 := by
    calc
      _ ≤ (degreeProfile (g0 - g1) j * degreeProfile g1 j) ^ 2 :=
        pow_le_pow_left₀ hp0 hsplit 2
      _ = degreeProfile (g0 - g1) j ^ 2 * degreeProfile g1 j ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hspend (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsq (pow_nonneg hL.le (2 * j))
  convert hmul using 1
  rw [div_pow, ← pow_mul, ← pow_mul]
  field_simp


/-- The same transfer with the two squared intensities supplied directly. -/
theorem profile_squared_scale_transfer (g0 g1 p2 L2 : ℝ) (j : ℕ)
    (hj : 2 ≤ j) (hg1 : 0 ≤ g1) (horder : g1 ≤ g0)
    (hphysical : (j : ℝ) * g0 ≤ 1) (hL : 0 < L2)
    (hbudget : 1 - (j : ℝ) * (g0 - g1) / 2 ≤ p2 / L2) :
    L2 ^ j * degreeProfile g0 j ^ 2 ≤ p2 ^ j * degreeProfile g1 j ^ 2 := by
  have hδ : 0 ≤ g0 - g1 := sub_nonneg.mpr horder
  have hphysδ : (j : ℝ) * (g0 - g1) ≤ 1 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hg1]
  have hp0 := degreeProfile_nonneg g0 j (by linarith) hphysical
  have hsplit := R016.profile_product_split g0 g1 j hg1 horder hphysical
  have hspend := degreeProfile_square_spending (g0 - g1) (p2 / L2) j hj hδ hphysδ hbudget
  have hsq : degreeProfile g0 j ^ 2 ≤ (p2 / L2) ^ j * degreeProfile g1 j ^ 2 := by
    calc
      _ ≤ (degreeProfile (g0 - g1) j * degreeProfile g1 j) ^ 2 := pow_le_pow_left₀ hp0 hsplit 2
      _ = degreeProfile (g0 - g1) j ^ 2 * degreeProfile g1 j ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hspend (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsq (pow_nonneg hL.le j)
  convert hmul using 1
  rw [div_pow]
  field_simp

end PoissonReserve.R019
