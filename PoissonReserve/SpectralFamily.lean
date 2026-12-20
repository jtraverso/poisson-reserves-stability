module

public import PoissonReserve.CubicMatrixBridge


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018 R018.CubicSpectral
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def finiteDot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

theorem finiteDot_combination (u x y : ι → ℝ) (a b : ℝ) :
    finiteDot u (fun i => a * x i + b * y i) =
      a * finiteDot u x + b * finiteDot u y := by
  unfold finiteDot
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem bilinear_left_eigenvector (B : ι → ι → ℝ) (v z : ι → ℝ) (ell : ℝ)
    (hsym : ∀ i j, B i j = B j i)
    (heigen : ∀ i, matVec B v i = ell * v i) :
    realBilinearForm B v z = ell * finiteDot v z := by
  unfold realBilinearForm finiteDot
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i, B i j * v i * z j) = matVec B v j * z j := by
      unfold matVec
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsym i j]
    _ = ell * (v j * z j) := by rw [heigen]; ring

theorem quad_reconstruction (B : ι → ι → ℝ) (z : ι → ℝ)
    (v : κ → ι → ℝ) (c : κ → ℝ)
    (hrepr : ∀ i, z i = ∑ k, c k * v k i) :
    realQuadraticForm B z = ∑ k, c k * realBilinearForm B (v k) z := by
  unfold realQuadraticForm realBilinearForm
  calc
    (∑ i, ∑ j, B i j * z i * z j) =
        ∑ i, ∑ j, ∑ k, c k * (B i j * v k i * z j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      nth_rw 1 [hrepr i]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ i, ∑ k, ∑ j, c k * (B i j * v k i * z j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, c k * (B i j * v k i * z j) := Finset.sum_comm
    _ = ∑ k, c k * ∑ i, ∑ j, B i j * v k i * z j := by
      simp_rw [Finset.mul_sum]

theorem spectral_family_nonpos_on_perp (B : ι → ι → ℝ) (u : ι → ℝ)
    (root : ι) (v : κ → ι → ℝ) (ell : κ → ℝ)
    (hsym : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 ≤ B i j)
    (hu : ∀ i, 0 < u i) (heigen : ∀ i, matVec B u i = 2 * u i)
    (hstar : ∀ i, i ≠ root → 0 < B root i)
    (hgap : ∀ z, quad B z ≤ energy (matVec B z) / 2)
    (hv : ∀ k, v k ≠ 0)
    (hveigen : ∀ k i, matVec B (v k) i = ell k * v k i)
    (hrepr : ∀ z i, z i = ∑ k, finiteDot (v k) z * v k i)
    (z : ι → ℝ) (horth : finiteDot u z = 0) :
    realQuadraticForm B z ≤ 0 := by
  rw [quad_reconstruction B z v (fun k => finiteDot (v k) z) (hrepr z)]
  apply Finset.sum_nonpos
  intro k _
  rw [bilinear_left_eigenvector B (v k) z (ell k) hsym (hveigen k)]
  by_cases hk : 0 < ell k
  · have hrig := (positive_eigenvector_rigidity B u (v k) root (ell k)
      hsym hB hu heigen hstar hgap (hv k) hk (hveigen k)).2
    have hz : finiteDot (v k) z = 0 := by
      unfold finiteDot
      calc
        (∑ i, v k i * z i) =
            (v k root / u root) * finiteDot u z := by
          unfold finiteDot
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hrig i]
          ring
        _ = 0 := by rw [horth]; ring
    simp [hz]
  · have hk0 : ell k ≤ 0 := le_of_not_gt hk
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hk0 (sq_nonneg (finiteDot (v k) z))]

theorem noPositivePlane_of_nonpos_on_perp (B : ι → ι → ℝ) (u : ι → ℝ)
    (hperp : ∀ z, finiteDot u z = 0 → realQuadraticForm B z ≤ 0) :
    HasNoPositivePlane B := by
  intro x y hp
  by_cases hx : finiteDot u x = 0
  · have hn := hperp x hx
    have hpos := hp 1 0 (Or.inl one_ne_zero)
    simpa using (not_lt_of_ge hn) (by simpa using hpos)
  · have hz : finiteDot u (fun i => finiteDot u y * x i + (-finiteDot u x) * y i) = 0 := by
      rw [finiteDot_combination]
      ring
    have hn := hperp _ hz
    have hpos := hp (finiteDot u y) (-finiteDot u x) (Or.inr (neg_ne_zero.mpr hx))
    exact (not_lt_of_ge hn) hpos

theorem spectral_family_noPositivePlane (B : ι → ι → ℝ) (u : ι → ℝ)
    (root : ι) (v : κ → ι → ℝ) (ell : κ → ℝ)
    (hsym : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 ≤ B i j)
    (hu : ∀ i, 0 < u i) (heigen : ∀ i, matVec B u i = 2 * u i)
    (hstar : ∀ i, i ≠ root → 0 < B root i)
    (hgap : ∀ z, quad B z ≤ energy (matVec B z) / 2)
    (hv : ∀ k, v k ≠ 0)
    (hveigen : ∀ k i, matVec B (v k) i = ell k * v k i)
    (hrepr : ∀ z i, z i = ∑ k, finiteDot (v k) z * v k i) :
    HasNoPositivePlane B :=
  noPositivePlane_of_nonpos_on_perp B u
    (spectral_family_nonpos_on_perp B u root v ell hsym hB hu heigen hstar hgap hv hveigen hrepr)

end PoissonReserve.R019
