module

public import PoissonReserve.ReverseCauchy
public import PoissonReserve.CubicSpectral


@[expose] public section

noncomputable section
open scoped BigOperators

namespace PoissonReserve.R019
open R018
open R018.CubicSpectral
variable {ι : Type*} [Fintype ι]

theorem quad_weighted_matrix_sum (A : ι → ι → ι → ℝ)
    (x v : ι → ℝ) :
    realQuadraticForm (fun j k => ∑ i, x i * A i j k) v =
      ∑ i, x i * realQuadraticForm (A i) v := by
  unfold realQuadraticForm realBilinearForm
  simp_rw [Finset.sum_mul]
  calc
    (∑ j, ∑ k, ∑ i, x i * A i j k * v j * v k) =
        ∑ j, ∑ i, ∑ k, x i * A i j k * v j * v k := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, x i * A i j k * v j * v k := Finset.sum_comm
    _ = ∑ i, x i * ∑ j, ∑ k, A i j k * v j * v k := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem cubic_reverse_cauchy_gap (A : ι → ι → ι → ℝ)
    (H : ι → ι → ℝ) (x f : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hf : ∀ i, 0 < f i)
    (hsym : ∀ i j k, A i j k = A i k j)
    (hplane : ∀ i, HasNoPositivePlane (A i))
    (hH : ∀ j k, H j k = ∑ i, x i * A i j k)
    (hQ : ∀ i, realQuadraticForm (A i) x = 2 * f i)
    (hcol : ∀ i v, realBilinearForm (A i) x v = matVec H v i)
    (v : ι → ℝ) :
    realQuadraticForm H v ≤ (1 / 2 : ℝ) *
      ∑ i, (x i / f i) * (matVec H v i) ^ 2 := by
  have hsum : (∑ i, x i * realQuadraticForm (A i) v) ≤
      ∑ i, x i * ((matVec H v i) ^ 2 / (2 * f i)) := by
    apply Finset.sum_le_sum
    intro i _
    have hqi : 0 < realQuadraticForm (A i) x := by
      rw [hQ i]
      exact mul_pos (by norm_num) (hf i)
    have hrc := reverse_cauchy_div_of_noPositivePlane (A i) (hsym i) (hplane i) x v hqi
    rw [hQ i, hcol i v] at hrc
    exact mul_le_mul_of_nonneg_left hrc (hx i).le
  have hmatrix : H = fun j k => ∑ i, x i * A i j k := by
    funext j k
    exact hH j k
  have heq : realQuadraticForm H v = ∑ i, x i * realQuadraticForm (A i) v := by
    rw [hmatrix, quad_weighted_matrix_sum]
  rw [heq]
  calc
    _ ≤ ∑ i, x i * ((matVec H v i) ^ 2 / (2 * f i)) := hsum
    _ = (1 / 2 : ℝ) * ∑ i, (x i / f i) * (matVec H v i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

def diagonalNormalize (H : ι → ι → ℝ) (s : ι → ℝ) (i j : ι) : ℝ :=
  s i * H i j * s j

theorem diagonalNormalize_quad (H : ι → ι → ℝ) (s z : ι → ℝ) :
    quad (diagonalNormalize H s) z =
      realQuadraticForm H (fun i => s i * z i) := by
  unfold quad realQuadraticForm realBilinearForm diagonalNormalize
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem diagonalNormalize_matVec (H : ι → ι → ℝ) (s z : ι → ℝ) (i : ι) :
    matVec (diagonalNormalize H s) z i =
      s i * matVec H (fun j => s j * z j) i := by
  unfold matVec diagonalNormalize
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem diagonalNormalize_gap (H : ι → ι → ℝ) (s : ι → ℝ)
    (hgap : ∀ v, realQuadraticForm H v ≤ (1 / 2 : ℝ) *
      ∑ i, s i ^ 2 * (matVec H v i) ^ 2) :
    ∀ z, quad (diagonalNormalize H s) z ≤
      energy (matVec (diagonalNormalize H s) z) / 2 := by
  intro z
  rw [diagonalNormalize_quad]
  have h := hgap (fun i => s i * z i)
  convert h using 1
  unfold energy
  simp_rw [diagonalNormalize_matVec, mul_pow]
  ring

theorem diagonalNormalize_eigenvector (H : ι → ι → ℝ)
    (s x f : ι → ℝ) (hs : ∀ i, 0 < s i)
    (hscale : ∀ i, s i ^ 2 * f i = x i)
    (heuler : ∀ i, matVec H x i = 2 * f i) :
    ∀ i, matVec (diagonalNormalize H s) (fun j => x j / s j) i =
      2 * (x i / s i) := by
  intro i
  rw [diagonalNormalize_matVec]
  have hfun : (fun j => s j * (x j / s j)) = x := by
    funext j
    have hj : s j ≠ 0 := ne_of_gt (hs j)
    field_simp
  rw [hfun, heuler i]
  have hi : s i ≠ 0 := ne_of_gt (hs i)
  field_simp [hi]
  nlinarith [hscale i]

omit [Fintype ι] in
theorem diagonalNormalize_symmetric (H : ι → ι → ℝ) (s : ι → ℝ)
    (hH : ∀ i j, H i j = H j i) :
    ∀ i j, diagonalNormalize H s i j = diagonalNormalize H s j i := by
  intro i j
  unfold diagonalNormalize
  rw [hH i j]
  ring

omit [Fintype ι] in
theorem diagonalNormalize_nonneg (H : ι → ι → ℝ) (s : ι → ℝ)
    (hH : ∀ i j, 0 ≤ H i j) (hs : ∀ i, 0 < s i) :
    ∀ i j, 0 ≤ diagonalNormalize H s i j :=
  fun i j => mul_nonneg (mul_nonneg (hs i).le (hH i j)) (hs j).le

omit [Fintype ι] in
theorem diagonalNormalize_star (H : ι → ι → ℝ) (s : ι → ℝ)
    (root : ι) (hH : ∀ i, i ≠ root → 0 < H root i) (hs : ∀ i, 0 < s i) :
    ∀ i, i ≠ root → 0 < diagonalNormalize H s root i :=
  fun i hi => mul_pos (mul_pos (hs root) (hH i hi)) (hs i)

theorem noPositivePlane_of_diagonalNormalize (H : ι → ι → ℝ) (s : ι → ℝ)
    (hs : ∀ i, s i ≠ 0) (hB : HasNoPositivePlane (diagonalNormalize H s)) :
    HasNoPositivePlane H := by
  intro x y hxy
  apply hB (fun i => x i / s i) (fun i => y i / s i)
  intro a b hab
  have heq : (fun i => s i * (a * (x i / s i) + b * (y i / s i))) =
      (fun i => a * x i + b * y i) := by
    funext i
    field_simp [hs i]
  change 0 < quad (diagonalNormalize H s)
    (fun i => a * (x i / s i) + b * (y i / s i))
  rw [diagonalNormalize_quad, heq]
  exact hxy a b hab


def tensorEvaluation (T : ι → ι → ι → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  ∑ k, x k * T k i j

def tensorGradient (T : ι → ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  realQuadraticForm (T i) x / 2

theorem tensorEvaluation_symmetric (T : ι → ι → ι → ℝ) (x : ι → ℝ)
    (hsym : ∀ i j k, T i j k = T i k j) :
    ∀ i j, tensorEvaluation T x i j = tensorEvaluation T x j i := by
  intro i j
  unfold tensorEvaluation
  apply Finset.sum_congr rfl
  intro k _
  rw [hsym k i j]

theorem tensorEvaluation_column (T : ι → ι → ι → ℝ) (x v : ι → ℝ)
    (hsym : ∀ i j k, T i j k = T j i k) (i : ι) :
    realBilinearForm (T i) x v = matVec (tensorEvaluation T x) v i := by
  unfold realBilinearForm matVec tensorEvaluation
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hsym i k j]
  ring

theorem tensorEvaluation_euler (T : ι → ι → ι → ℝ) (x : ι → ℝ)
    (hsym : ∀ i j k, T i j k = T j i k) (i : ι) :
    matVec (tensorEvaluation T x) x i = 2 * tensorGradient T x i := by
  rw [← tensorEvaluation_column T x x hsym i]
  unfold tensorGradient realQuadraticForm
  ring

theorem tensorEvaluation_nonneg (T : ι → ι → ι → ℝ) (x : ι → ℝ)
    (hT : ∀ i j k, 0 ≤ T i j k) (hx : ∀ i, 0 < x i) :
    ∀ i j, 0 ≤ tensorEvaluation T x i j := by
  intro i j
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hx k).le (hT k i j))

theorem tensorEvaluation_star (T : ι → ι → ι → ℝ) (x : ι → ℝ)
    (root : ι) (hT : ∀ i j k, 0 ≤ T i j k)
    (hroot : ∀ i, 0 < T root root i) (hx : ∀ i, 0 < x i) :
    ∀ i, 0 < tensorEvaluation T x root i := by
  intro i
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hx k).le (hT k root i))
    ⟨root, Finset.mem_univ root, mul_pos (hx root) (hroot i)⟩

theorem tensorGradient_pos (T : ι → ι → ι → ℝ) (x : ι → ℝ)
    (root : ι) (hT : ∀ i j k, 0 ≤ T i j k)
    (hfirst : ∀ i j k, T i j k = T j i k)
    (hlast : ∀ i j k, T i j k = T i k j)
    (hroot : ∀ i, 0 < T root root i) (hx : ∀ i, 0 < x i) :
    ∀ i, 0 < tensorGradient T x i := by
  intro i
  have hnonneg : ∀ j k, 0 ≤ T i j k * x j * x k :=
    fun j k => mul_nonneg (mul_nonneg (hT i j k) (hx j).le) (hx k).le
  have hcoef : 0 < T i root root := by
    rw [hfirst i root root, hlast root i root]
    exact hroot i
  have hrow : 0 < ∑ k, T i root k * x root * x k :=
    Finset.sum_pos' (fun k _ => hnonneg root k)
      ⟨root, Finset.mem_univ root, mul_pos (mul_pos hcoef (hx root)) (hx root)⟩
  have hquad : 0 < realQuadraticForm (T i) x :=
    Finset.sum_pos' (fun j _ => Finset.sum_nonneg (fun k _ => hnonneg j k))
      ⟨root, Finset.mem_univ root, hrow⟩
  exact div_pos hquad (by norm_num)

theorem tensor_cubic_gap (T : ι → ι → ι → ℝ) (x : ι → ℝ)
    (root : ι) (hT : ∀ i j k, 0 ≤ T i j k)
    (hfirst : ∀ i j k, T i j k = T j i k)
    (hlast : ∀ i j k, T i j k = T i k j)
    (hroot : ∀ i, 0 < T root root i) (hx : ∀ i, 0 < x i)
    (hplane : ∀ i, HasNoPositivePlane (T i)) (v : ι → ℝ) :
    realQuadraticForm (tensorEvaluation T x) v ≤ (1 / 2 : ℝ) *
      ∑ i, (x i / tensorGradient T x i) * (matVec (tensorEvaluation T x) v i) ^ 2 := by
  apply cubic_reverse_cauchy_gap T (tensorEvaluation T x) x (tensorGradient T x)
    hx (tensorGradient_pos T x root hT hfirst hlast hroot hx) hlast hplane
  · intro j k
    rfl
  · intro i
    unfold tensorGradient
    ring
  · intro i w
    exact tensorEvaluation_column T x w hfirst i

end PoissonReserve.R019
