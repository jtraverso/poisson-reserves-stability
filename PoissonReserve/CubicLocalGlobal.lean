module

public import PoissonReserve.CubicSignature


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018 R018.CubicSpectral
variable {ι : Type*} [Fintype ι]

/-- The cubic local-to-global matrix theorem. All slices have no positive
plane; nonnegative symmetric coefficients and a positive root star propagate
that conclusion to every evaluation in the strictly positive orthant. -/
theorem tensor_local_global_noPositivePlane (T : ι → ι → ι → ℝ)
    (x : ι → ℝ) (root : ι)
    (hT : ∀ i j k, 0 ≤ T i j k)
    (hfirst : ∀ i j k, T i j k = T j i k)
    (hlast : ∀ i j k, T i j k = T i k j)
    (hroot : ∀ i, 0 < T root root i)
    (hx : ∀ i, 0 < x i)
    (hplane : ∀ i, HasNoPositivePlane (T i)) :
    HasNoPositivePlane (tensorEvaluation T x) := by
  let H := tensorEvaluation T x
  let f := tensorGradient T x
  let s : ι → ℝ := fun i => Real.sqrt (x i / f i)
  let u : ι → ℝ := fun i => x i / s i
  have hf : ∀ i, 0 < f i :=
    tensorGradient_pos T x root hT hfirst hlast hroot hx
  have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (div_pos (hx i) (hf i))
  have hu : ∀ i, 0 < u i := fun i => div_pos (hx i) (hs i)
  have hsq : ∀ i, s i ^ 2 = x i / f i := by
    intro i
    exact Real.sq_sqrt (div_nonneg (hx i).le (hf i).le)
  have hscale : ∀ i, s i ^ 2 * f i = x i := by
    intro i
    rw [hsq i]
    exact div_mul_cancel₀ _ (ne_of_gt (hf i))
  have heuler : ∀ i, matVec H x i = 2 * f i := tensorEvaluation_euler T x hfirst
  have hgapH : ∀ v, realQuadraticForm H v ≤ (1 / 2 : ℝ) *
      ∑ i, s i ^ 2 * (matVec H v i) ^ 2 := by
    intro v
    simp_rw [hsq]
    exact tensor_cubic_gap T x root hT hfirst hlast hroot hx hplane v
  have hsymH : ∀ i j, H i j = H j i := tensorEvaluation_symmetric T x hlast
  have hnonnegH : ∀ i j, 0 ≤ H i j := tensorEvaluation_nonneg T x hT hx
  have hstarH : ∀ i, i ≠ root → 0 < H root i :=
    fun i _ => tensorEvaluation_star T x root hT hroot hx i
  have hB := nonnegative_matrix_noPositivePlane (diagonalNormalize H s) u root
    (diagonalNormalize_symmetric H s hsymH)
    (diagonalNormalize_nonneg H s hnonnegH hs) hu
    (diagonalNormalize_eigenvector H s x f hs hscale heuler)
    (diagonalNormalize_star H s root hstarH hs)
    (diagonalNormalize_gap H s hgapH)
  exact noPositivePlane_of_diagonalNormalize H s (fun i => ne_of_gt (hs i)) hB

end PoissonReserve.R019
