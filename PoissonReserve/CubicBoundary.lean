module

public import PoissonReserve.ReverseCauchy
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Ring.Real


@[expose] public section

noncomputable section
open scoped BigOperators Topology

namespace PoissonReserve.R019
open R018

variable {ι : Type*} [Fintype ι]

theorem realQuadraticForm_matrix_scale (M : ι → ι → ℝ) (c : ℝ) (v : ι → ℝ) :
    realQuadraticForm (fun i j => c * M i j) v = c * realQuadraticForm M v := by
  unfold realQuadraticForm realBilinearForm
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem noPositivePlane_matrix_scale (M : ι → ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hM : HasNoPositivePlane M) :
    HasNoPositivePlane (fun i j => c * M i j) := by
  intro x y hp
  apply hM x y
  intro a b hab
  have h := hp a b hab
  rw [realQuadraticForm_matrix_scale] at h
  exact pos_of_mul_pos_right h hc.le

theorem noPositivePlane_of_reverseCauchy (M : ι → ι → ℝ) (r : ι → ℝ)
    (hr : 0 < realQuadraticForm M r)
    (hbound : ∀ v, realQuadraticForm M r * realQuadraticForm M v ≤
      (realBilinearForm M r v) ^ 2) : HasNoPositivePlane M := by
  have hkernel : ∀ v, realBilinearForm M r v = 0 → realQuadraticForm M v ≤ 0 := by
    intro v hv
    have h := hbound v
    rw [hv, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    nlinarith
  intro x y hp
  by_cases hx : realBilinearForm M r x = 0
  · have hn := hkernel x hx
    have hpos := hp 1 0 (Or.inl one_ne_zero)
    simp only [one_mul, zero_mul, add_zero] at hpos
    linarith
  · let a := realBilinearForm M r y
    let b := -realBilinearForm M r x
    have hb : b ≠ 0 := neg_ne_zero.mpr hx
    have hz : realBilinearForm M r (fun i => a * x i + b * y i) = 0 := by
      rw [realBilinearForm_linear_right]
      dsimp [a, b]
      ring
    have hn := hkernel _ hz
    have hpos := hp a b (Or.inr hb)
    linarith

theorem continuous_bilinear_matrix (M : ℝ → ι → ι → ℝ)
    (hM : ∀ i j, Continuous (fun t => M t i j)) (x y : ι → ℝ) :
    Continuous (fun t => realBilinearForm (M t) x y) := by
  unfold realBilinearForm
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((hM i j).mul continuous_const).mul continuous_const

theorem continuous_quadratic_matrix (M : ℝ → ι → ι → ℝ)
    (hM : ∀ i j, Continuous (fun t => M t i j)) (x : ι → ℝ) :
    Continuous (fun t => realQuadraticForm (M t) x) :=
  continuous_bilinear_matrix M hM x x

omit [Fintype ι] in
theorem inequality_at_zero_of_positive (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 < t → f t ≤ g t) : f 0 ≤ g 0 := by
  have hs : IsClosed {t : ℝ | f t ≤ g t} := isClosed_le hf hg
  have hsub : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | f t ≤ g t} := fun t ht => h t ht
  have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp
  exact (closure_minimal hsub hs) hzero

theorem noPositivePlane_continuous_boundary (M : ℝ → ι → ι → ℝ)
    (hM : ∀ i j, Continuous (fun t => M t i j))
    (hsym : ∀ t i j, M t i j = M t j i)
    (r : ι → ℝ) (hr0 : 0 < realQuadraticForm (M 0) r)
    (hrpos : ∀ t, 0 < t → 0 < realQuadraticForm (M t) r)
    (hplane : ∀ t, 0 < t → HasNoPositivePlane (M t)) :
    HasNoPositivePlane (M 0) := by
  apply noPositivePlane_of_reverseCauchy (M 0) r hr0
  intro v
  apply inequality_at_zero_of_positive
    (fun t => realQuadraticForm (M t) r * realQuadraticForm (M t) v)
    (fun t => realBilinearForm (M t) r v ^ 2)
  · exact (continuous_quadratic_matrix M hM r).mul (continuous_quadratic_matrix M hM v)
  · exact (continuous_bilinear_matrix M hM r v).pow 2
  · intro t ht
    exact reverse_cauchy_of_noPositivePlane (M t) (hsym t) (hplane t ht) r v (hrpos t ht)

end PoissonReserve.R019
