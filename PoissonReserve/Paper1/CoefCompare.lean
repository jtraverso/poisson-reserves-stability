module

public import PoissonReserve.Paper1.TopologyExcess
public import PoissonReserve.Paper1.LocalCatalogue

/-!
# P3: the excesses increase with time

Each excess at time `h` is at most its catalogue value at the end `X` of the window.
-/

@[expose] public section


set_option linter.unusedSectionVars false

noncomputable section
namespace PoissonReserve.Paper1

variable {o : Bool}

theorem cast_cA (X : ℚ) (m : ℕ) : ((cA o X m : ℚ) : ℝ) = topologyCoeff o m * X := by
  unfold cA muQ topologyCoeff
  split_ifs <;> push_cast <;> ring

theorem topologyCoeff_bounds (m : ℕ) : 1/2 ≤ topologyCoeff o m ∧ topologyCoeff o m ≤ 53/100 := by
  unfold topologyCoeff; split_ifs <;> constructor <;> norm_num

variable {h : ℝ} (h0 : 0 ≤ h) {X : ℚ} (hX : timeX h ≤ X) (hX1 : X ≤ 1/4)
include h0 hX hX1

theorem excOI_00_le (m : ℕ) : excOI (topoFactor (topologyCoeff o m) h) 0 0 ≤ (cA o X m : ℚ) := by
  rw [excOI_00 _ _ h0, cast_cA]
  have := (topologyCoeff_bounds (o := o) m).1
  exact mul_le_mul_of_nonneg_left hX (by linarith)

theorem excOI_10_le (m : ℕ) : excOI (topoFactor (topologyCoeff o m) h) 1 0 ≤ (cOI o X m : ℚ) := by
  obtain ⟨a, b⟩ := topologyCoeff_bounds (o := o) m
  have x0 : 0 ≤ timeX h := by unfold timeX; positivity
  have X0 : (0 : ℝ) ≤ X := x0.trans hX
  rw [excOI_10 _ _ h0]
  simp only [cOI]
  push_cast
  rw [cast_cA]
  set μ := topologyCoeff o m
  refine sub_le_sub_right ?_ 1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : 0 ≤ 2 - μ)]

theorem excOO_01_le (m : ℕ) : excOO (topoFactor (topologyCoeff o m) h) 0 1 ≤ (cOO o X m : ℚ) := by
  obtain ⟨a, b⟩ := topologyCoeff_bounds (o := o) m
  have x0 : 0 ≤ timeX h := by unfold timeX; positivity
  have X0 : (0 : ℝ) ≤ X := x0.trans hX
  have X1 : (X : ℝ) ≤ 1/4 := by
    have := (Rat.cast_le (K := ℝ)).2 hX1
    push_cast at this; exact this
  rw [excOO_01 _ _ h0]
  simp only [cOO]
  push_cast
  rw [cast_cA]
  set μ := topologyCoeff o m
  set x := timeX h
  refine sub_le_sub_right ?_ 1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have k1 : μ ^ 2 * (x + X) ≤ 3/10 := by
    have : μ ^ 2 ≤ 3/10 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : 0 ≤ x + X)]
  have k2 : 2 * μ ^ 2 * (x * X) ≤ 3/10 := by
    have : μ ^ 2 ≤ 3/10 := by nlinarith
    have : x * X ≤ 1/4 := by nlinarith
    nlinarith [mul_nonneg x0 X0, sq_nonneg μ]
  have k3 : 0 ≤ 2 - 2 * μ - μ ^ 2 * (x + X) - 2 * μ ^ 2 * (x * X) := by linarith
  have k4 := mul_nonneg (sub_nonneg.2 hX) k3
  nlinarith

theorem excOI_T0_le : excOI (topoFactor (1/2) h) 0 0 ≤ (cT X false : ℚ) := by
  rw [excOI_00 _ _ h0]
  simp only [cT, Bool.false_eq_true, ite_false]
  push_cast
  linarith

theorem excOI_T1_le (h1 : h ≤ 1) : excOI (topoFactor (1/2) h) 0 1 ≤ (cT X true : ℚ) := by
  have x0 : 0 ≤ timeX h := by unfold timeX; positivity
  have X0 : (0 : ℝ) ≤ X := x0.trans hX
  have X1 : (X : ℝ) ≤ 1/4 := by
    have := (Rat.cast_le (K := ℝ)).2 hX1
    push_cast at this; exact this
  rw [excOI_01 _ _ h0 (by norm_num) h1]
  simp only [cT, ite_true]
  push_cast
  set x := timeX h
  refine sub_le_sub_right ?_ 1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have k3 : (0 : ℝ) ≤ 1/2 - 1/2 * (x + X) - x * X := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hX) k3]

omit hX hX1 in
theorem exc_nonneg (μ : ℝ) (hμ : 1/2 ≤ μ) (hμ1 : μ ≤ 1) (h1 : h ≤ 1) :
    0 ≤ excOI (topoFactor μ h) 0 0 ∧ 0 ≤ excOI (topoFactor μ h) 1 0 ∧
      (μ = 1/2 → 0 ≤ excOI (topoFactor μ h) 0 1) ∧
      excOI (topoFactor μ h) 0 0 ≤ μ * (1/4) ∧ excOI (topoFactor μ h) 1 0 ≤ 1/3 ∧
      (μ = 1/2 → excOI (topoFactor μ h) 0 1 ≤ 1/3) := by
  obtain ⟨x0, x1⟩ := timeX_bounds h h0 h1
  rw [excOI_00 _ _ h0, excOI_10 _ _ h0, excOI_01 _ _ h0 (by linarith) h1]
  set x := timeX h
  have hp : 0 < 1 + μ * x := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, by nlinarith, ?_, ?_⟩
  · rw [sub_nonneg, one_le_div hp]; nlinarith
  · rintro rfl
    rw [sub_nonneg, one_le_div (by positivity)]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]; nlinarith
  · rintro rfl
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith

end PoissonReserve.Paper1
