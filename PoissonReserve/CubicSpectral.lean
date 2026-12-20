module

public import PoissonReserve.ConditionalCurvature

/-!
# The finite matrix step in the cubic local-to-global argument

A symmetric entrywise nonnegative matrix with a strictly positive eigenvector
of eigenvalue two has a weighted Dirichlet identity. A positive star makes the
equality space one-dimensional. Combined with the quadratic inequality
`B ≤ B² / 2`, every positive eigenvalue is two and its eigenvectors are
proportional to the given positive vector. No matrix-signature conclusion is
assumed in these hypotheses.
-/

@[expose] public section


noncomputable section

open scoped BigOperators

namespace PoissonReserve.R018.CubicSpectral

variable {ι : Type*} [Fintype ι]

def matVec (B : ι → ι → ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, B i j * z j

def energy (z : ι → ℝ) : ℝ := ∑ i, z i ^ 2

def quad (B : ι → ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * z i * z j

def dirichlet (B : ι → ι → ℝ) (u z : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * u i * u j * (z i / u i - z j / u j) ^ 2

theorem quad_eq_sum_matVec (B : ι → ι → ℝ) (z : ι → ℝ) :
    quad B z = ∑ i, z i * matVec B z i := by
  unfold quad matVec
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem energy_nonneg (z : ι → ℝ) : 0 ≤ energy z :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (z i))

theorem energy_pos (z : ι → ℝ) (hz : z ≠ 0) : 0 < energy z := by
  have hex : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg (z j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

theorem energy_smul (a : ℝ) (z : ι → ℝ) :
    energy (fun i => a * z i) = a ^ 2 * energy z := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quad_of_eigenvector (B : ι → ι → ℝ) (z : ι → ℝ) (ell : ℝ)
    (hz : ∀ i, matVec B z i = ell * z i) :
    quad B z = ell * energy z := by
  rw [quad_eq_sum_matVec]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz i]
  ring

omit [Fintype ι] in
theorem dirichlet_term_expansion (B : ι → ι → ℝ) (u z : ι → ℝ)
    (hu : ∀ i, 0 < u i) (i j : ι) :
    B i j * u i * u j * (z i / u i - z j / u j) ^ 2 =
      B i j * (u j / u i) * z i ^ 2 +
      B i j * (u i / u j) * z j ^ 2 - 2 * (B i j * z i * z j) := by
  have hi : u i ≠ 0 := ne_of_gt (hu i)
  have hj : u j ≠ 0 := ne_of_gt (hu j)
  field_simp
  ring

theorem weighted_row_energy (B : ι → ι → ℝ) (u z : ι → ℝ)
    (hu : ∀ i, 0 < u i) (heigen : ∀ i, matVec B u i = 2 * u i) :
    (∑ i, ∑ j, B i j * (u j / u i) * z i ^ 2) = 2 * energy z := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, B i j * (u j / u i) * z i ^ 2) =
        z i ^ 2 / u i * matVec B u i := by
      unfold matVec
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 2 * z i ^ 2 := by
      rw [heigen i]
      have hi : u i ≠ 0 := ne_of_gt (hu i)
      field_simp

theorem dirichlet_identity (B : ι → ι → ℝ) (u z : ι → ℝ)
    (hB : ∀ i j, B i j = B j i) (hu : ∀ i, 0 < u i)
    (heigen : ∀ i, matVec B u i = 2 * u i) :
    2 * energy z - quad B z = dirichlet B u z / 2 := by
  have hfirst := weighted_row_energy B u z hu heigen
  have hsecond : (∑ i, ∑ j, B i j * (u i / u j) * z j ^ 2) =
      2 * energy z := by
    rw [Finset.sum_comm]
    convert hfirst using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hB j i]
  have hcross : (∑ i, ∑ j, 2 * (B i j * z i * z j)) = 2 * quad B z := by
    simp only [quad, Finset.mul_sum]
  have hexpand : dirichlet B u z = 4 * energy z - 2 * quad B z := by
    unfold dirichlet
    simp_rw [dirichlet_term_expansion B u z hu, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [hfirst, hsecond, hcross]
    ring
  rw [hexpand]
  ring

omit [Fintype ι] in
theorem dirichlet_term_nonneg (B : ι → ι → ℝ) (u z : ι → ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hu : ∀ i, 0 < u i) (i j : ι) :
    0 ≤ B i j * u i * u j * (z i / u i - z j / u j) ^ 2 :=
  mul_nonneg (mul_nonneg (mul_nonneg (hB i j) (hu i).le) (hu j).le)
    (sq_nonneg _)

theorem dirichlet_nonneg (B : ι → ι → ℝ) (u z : ι → ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hu : ∀ i, 0 < u i) :
    0 ≤ dirichlet B u z :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => dirichlet_term_nonneg B u z hB hu i j))

theorem quad_le_twice_energy (B : ι → ι → ℝ) (u z : ι → ℝ)
    (hsym : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 ≤ B i j)
    (hu : ∀ i, 0 < u i) (heigen : ∀ i, matVec B u i = 2 * u i) :
    quad B z ≤ 2 * energy z := by
  have hid := dirichlet_identity B u z hsym hu heigen
  have hpos := dirichlet_nonneg B u z hB hu
  linarith

theorem dirichlet_term_eq_zero (B : ι → ι → ℝ) (u z : ι → ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hu : ∀ i, 0 < u i)
    (hz : dirichlet B u z = 0) (i j : ι) :
    B i j * u i * u j * (z i / u i - z j / u j) ^ 2 = 0 := by
  have hrow : ∀ i, 0 ≤ ∑ j, B i j * u i * u j *
      (z i / u i - z j / u j) ^ 2 := by
    intro i
    exact Finset.sum_nonneg (fun j _ => dirichlet_term_nonneg B u z hB hu i j)
  have hi : (∑ j, B i j * u i * u j * (z i / u i - z j / u j) ^ 2) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hrow k)).mp hz i
      (Finset.mem_univ i)
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => dirichlet_term_nonneg B u z hB hu i k)).mp hi j (Finset.mem_univ j)

theorem top_equality_rigidity (B : ι → ι → ℝ) (u z : ι → ℝ) (root : ι)
    (hsym : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 ≤ B i j)
    (hu : ∀ i, 0 < u i) (heigen : ∀ i, matVec B u i = 2 * u i)
    (hstar : ∀ i, i ≠ root → 0 < B root i)
    (hz : quad B z = 2 * energy z) :
    ∀ i, z i = (z root / u root) * u i := by
  have hdir : dirichlet B u z = 0 := by
    have h := dirichlet_identity B u z hsym hu heigen
    rw [hz] at h
    linarith
  intro i
  by_cases hir : i = root
  · subst i
    have hr : u root ≠ 0 := ne_of_gt (hu root)
    field_simp
  · have ht := dirichlet_term_eq_zero B u z hB hu hdir root i
    have hcoef : B root i * u root * u i ≠ 0 :=
      ne_of_gt (mul_pos (mul_pos (hstar i hir) (hu root)) (hu i))
    have hsquare : (z root / u root - z i / u i) ^ 2 = 0 :=
      (mul_eq_zero.mp ht).resolve_left hcoef
    have hratio : z root / u root = z i / u i := by nlinarith [sq_nonneg (z root / u root - z i / u i)]
    have hui : u i ≠ 0 := ne_of_gt (hu i)
    calc
      z i = (z i / u i) * u i := by field_simp
      _ = (z root / u root) * u i := by rw [hratio]

theorem positive_eigenvalue_eq_two (B : ι → ι → ℝ) (u z : ι → ℝ) (ell : ℝ)
    (hsym : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 ≤ B i j)
    (hu : ∀ i, 0 < u i) (heigen : ∀ i, matVec B u i = 2 * u i)
    (hgap : ∀ v, quad B v ≤ energy (matVec B v) / 2)
    (hz : z ≠ 0) (hell : 0 < ell) (hvec : ∀ i, matVec B z i = ell * z i) :
    ell = 2 := by
  have henergy : 0 < energy z := energy_pos z hz
  have hq := quad_of_eigenvector B z ell hvec
  have hupp := quad_le_twice_energy B u z hsym hB hu heigen
  rw [hq] at hupp
  have hellupp : ell ≤ 2 := le_of_mul_le_mul_right hupp henergy
  have hmat : matVec B z = fun i => ell * z i := funext hvec
  have hg := hgap z
  rw [hq, hmat, energy_smul] at hg
  have hg' : ell * energy z ≤ (ell ^ 2 / 2) * energy z := by nlinarith [hg]
  have hellgap : ell ≤ ell ^ 2 / 2 := le_of_mul_le_mul_right hg' henergy
  nlinarith

theorem positive_eigenvector_rigidity (B : ι → ι → ℝ) (u z : ι → ℝ)
    (root : ι) (ell : ℝ)
    (hsym : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 ≤ B i j)
    (hu : ∀ i, 0 < u i) (heigen : ∀ i, matVec B u i = 2 * u i)
    (hstar : ∀ i, i ≠ root → 0 < B root i)
    (hgap : ∀ v, quad B v ≤ energy (matVec B v) / 2)
    (hz : z ≠ 0) (hell : 0 < ell) (hvec : ∀ i, matVec B z i = ell * z i) :
    ell = 2 ∧ ∀ i, z i = (z root / u root) * u i := by
  have helltwo := positive_eigenvalue_eq_two B u z ell hsym hB hu heigen hgap hz hell hvec
  refine ⟨helltwo, top_equality_rigidity B u z root hsym hB hu heigen hstar ?_⟩
  simpa [helltwo] using quad_of_eigenvector B z ell hvec

end PoissonReserve.R018.CubicSpectral
