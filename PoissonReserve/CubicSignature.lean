module

public import PoissonReserve.SpectralFamily
public import Mathlib.Analysis.Matrix.Spectrum


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018 R018.CubicSpectral
variable {ι : Type*} [Fintype ι]

/-- The matrix step is closed using mathlib's proved real symmetric spectral
theorem. The spectral family is constructed here, rather than assumed. -/
theorem nonnegative_matrix_noPositivePlane (B : ι → ι → ℝ) (u : ι → ℝ)
    (root : ι)
    (hsym : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 ≤ B i j)
    (hu : ∀ i, 0 < u i) (heigen : ∀ i, matVec B u i = 2 * u i)
    (hstar : ∀ i, i ≠ root → 0 < B root i)
    (hgap : ∀ z, quad B z ≤ energy (matVec B z) / 2) :
    HasNoPositivePlane B := by
  classical
  let M : Matrix ι ι ℝ := Matrix.of B
  have hherm : Matrix.IsHermitian M := by
    apply Matrix.IsHermitian.ext
    intro i j
    change star (B j i) = B i j
    simpa using hsym j i
  let basis := hherm.eigenvectorBasis
  let vectors : ι → ι → ℝ := fun k i => basis k i
  apply spectral_family_noPositivePlane B u root vectors hherm.eigenvalues
    hsym hB hu heigen hstar hgap
  · intro k hzero
    have hz : basis k = 0 := by
      apply PiLp.ext
      intro i
      have hi := congrFun hzero i
      exact hi
    exact basis.orthonormal.ne_zero k hz
  · intro k i
    have h := congrFun (hherm.mulVec_eigenvectorBasis k) i
    simpa [matVec, Matrix.mulVec, dotProduct, vectors, basis, M] using h
  · intro z i
    have h := congrArg (fun w : EuclideanSpace ℝ ι => w i)
      (basis.sum_repr' (WithLp.toLp 2 z))
    simpa [finiteDot, PiLp.inner_apply, vectors, mul_comm] using h.symm

end PoissonReserve.R019
