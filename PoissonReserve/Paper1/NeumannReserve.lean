module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid

/-!
# P3: the Neumann reserve (R035)

On a safe set `T` let `P` be the source-pair matrix with a nonnegative right inverse `P⁻¹`,
`N ≥ 0` the safe incidence matrix and `b ≥ 0` the private indicator. The iterates
`w₀ = 0`, `w_{k+1} = P⁻¹ (b + N w_k)` (extended by zero off `T`) increase and satisfy
`(P - N) w_k ≤ b`. If their masses are bounded they converge to a reserve `v` with
`(P - N) v ≤ b` that dominates every iterate. Whenever `M ≤ P - N` on `T` and `M ≤ 0`
from outside `T` into `T`, the reserve is feasible: `M v ≤ r` for every `r ≥ b`, `r ≥ 0`.
A capacity of `M` bounds the masses.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace PoissonReserve.Paper1

variable {E : Type*} [DecidableEq E]

/-- `X u` with the sum restricted to `T`. -/
def tApp (T : Finset E) (X : E → E → ℝ) (u : E → ℝ) (e : E) : ℝ := ∑ f ∈ T, X e f * u f

/-- The truncated Neumann iterates, zero off `T`. -/
def neumannIter (T : Finset E) (Pinv N : E → E → ℝ) (b : E → ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun e =>
      if e ∈ T then tApp T Pinv (fun f => b f + tApp T N (neumannIter T Pinv N b k) f) e else 0

/-- What the propagation needs from `P`, `P⁻¹`, `N` and `b`. -/
structure NeumannData (T : Finset E) (P Pinv N : E → E → ℝ) (b : E → ℝ) : Prop where
  pinv_nonneg : ∀ e ∈ T, ∀ f ∈ T, 0 ≤ Pinv e f
  n_nonneg : ∀ e ∈ T, ∀ f ∈ T, 0 ≤ N e f
  b_nonneg : ∀ e ∈ T, 0 ≤ b e
  inv : ∀ x : E → ℝ, ∀ e ∈ T, tApp T P (fun f => tApp T Pinv x f) e = x e

omit [DecidableEq E] in
theorem tApp_mono {T : Finset E} {X : E → E → ℝ} {u u' : E → ℝ} {e : E}
    (hX : ∀ f ∈ T, 0 ≤ X e f) (hu : ∀ f ∈ T, u f ≤ u' f) : tApp T X u e ≤ tApp T X u' e :=
  Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hu f hf) (hX f hf)

omit [DecidableEq E] in
theorem tApp_nonneg {T : Finset E} {X : E → E → ℝ} {u : E → ℝ} {e : E}
    (hX : ∀ f ∈ T, 0 ≤ X e f) (hu : ∀ f ∈ T, 0 ≤ u f) : 0 ≤ tApp T X u e :=
  Finset.sum_nonneg fun f hf => mul_nonneg (hX f hf) (hu f hf)

omit [DecidableEq E] in
theorem tApp_zero (T : Finset E) (X : E → E → ℝ) (e : E) : tApp T X (fun _ => 0) e = 0 := by
  simp [tApp]

section Iter
variable {T : Finset E} {P Pinv N : E → E → ℝ} {b : E → ℝ}

theorem neumannIter_off (k : ℕ) (e : E) (he : e ∉ T) : neumannIter T Pinv N b k e = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [neumannIter, he]

theorem neumannIter_nonneg (h : NeumannData T P Pinv N b) :
    ∀ k e, 0 ≤ neumannIter T Pinv N b k e := by
  intro k
  induction k with
  | zero => intro e; exact le_rfl
  | succ k ih =>
    intro e
    simp only [neumannIter]
    split_ifs with he
    · exact tApp_nonneg (h.pinv_nonneg e he) fun f hf =>
        add_nonneg (h.b_nonneg f hf) (tApp_nonneg (h.n_nonneg f hf) fun g _ => ih g)
    · exact le_rfl

theorem neumannIter_mono (h : NeumannData T P Pinv N b) :
    ∀ k e, neumannIter T Pinv N b k e ≤ neumannIter T Pinv N b (k + 1) e := by
  intro k
  induction k with
  | zero => intro e; exact neumannIter_nonneg h 1 e
  | succ k ih =>
    intro e
    show neumannIter T Pinv N b (k + 1) e ≤ neumannIter T Pinv N b (k + 1 + 1) e
    simp only [neumannIter]
    split_ifs with he
    · exact tApp_mono (h.pinv_nonneg e he) fun f hf =>
        add_le_add_right (tApp_mono (h.n_nonneg f hf) fun g _ => ih g) _
    · exact le_rfl

theorem neumannIter_P (h : NeumannData T P Pinv N b) (k : ℕ) (e : E) (he : e ∈ T) :
    tApp T P (neumannIter T Pinv N b (k + 1)) e =
      b e + tApp T N (neumannIter T Pinv N b k) e := by
  have : tApp T P (neumannIter T Pinv N b (k + 1)) e =
      tApp T P (fun f => tApp T Pinv (fun g => b g + tApp T N (neumannIter T Pinv N b k) g) f) e :=
    Finset.sum_congr rfl fun f hf => by simp [neumannIter, hf]
  rw [this, h.inv _ e he]

/-- `(P - N) w_k ≤ b` on `T`. -/
theorem neumannIter_feasible (h : NeumannData T P Pinv N b) (k : ℕ) (e : E) (he : e ∈ T) :
    tApp T P (neumannIter T Pinv N b k) e - tApp T N (neumannIter T Pinv N b k) e ≤ b e := by
  cases k with
  | zero =>
    have h0 : neumannIter T Pinv N b 0 = fun _ => 0 := rfl
    rw [h0, tApp_zero, tApp_zero]; simpa using h.b_nonneg e he
  | succ k =>
    rw [neumannIter_P h k e he]
    have := tApp_mono (X := N) (e := e) (h.n_nonneg e he) fun g _ => neumannIter_mono h k g
    linarith

/-- **The Neumann reserve.** Bounded iterates converge to a reserve dominating each of them. -/
theorem neumann_limit (h : NeumannData T P Pinv N b) (B : ℝ)
    (hB : ∀ k, ∑ e ∈ T, neumannIter T Pinv N b k e ≤ B) :
    ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧ (∀ e, e ∉ T → v e = 0) ∧
      (∀ k e, neumannIter T Pinv N b k e ≤ v e) ∧
      (∀ e ∈ T, tApp T P v e - tApp T N v e ≤ b e) := by
  set w := neumannIter T Pinv N b with hw
  have hmono : ∀ e, Monotone fun k => w k e := fun e =>
    monotone_nat_of_le_succ fun k => neumannIter_mono h k e
  have hbdd : ∀ e, BddAbove (Set.range fun k => w k e) := by
    intro e
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases he : e ∈ T
    · exact le_max_of_le_left ((Finset.single_le_sum (f := fun e => w k e)
        (fun f _ => neumannIter_nonneg h k f) he).trans (hB k))
    · simp only [hw, neumannIter_off k e he]; exact le_max_right _ _
  have hlim : ∀ e, Tendsto (fun k => w k e) atTop (𝓝 (⨆ k, w k e)) := fun e =>
    tendsto_atTop_ciSup (hmono e) (hbdd e)
  refine ⟨fun e => ⨆ k, w k e, fun e => ?_, fun e he => ?_, fun k e => le_ciSup (hbdd e) k,
    fun e he => ?_⟩
  · exact (neumannIter_nonneg h 0 e).trans (le_ciSup (hbdd e) 0)
  · simp only [hw, neumannIter_off _ e he, ciSup_const]
  · have hT : ∀ X : E → E → ℝ, Tendsto (fun k => tApp T X (w k) e) atTop
        (𝓝 (tApp T X (fun e => ⨆ k, w k e) e)) := fun X =>
      tendsto_finsetSum _ fun f _ => (hlim f).const_mul _
    exact le_of_tendsto' ((hT P).sub (hT N)) fun k => neumannIter_feasible h k e he

end Iter

/-- **Feasibility of the reserve.** If `M ≤ P - N` on `T`, `M ≤ 0` from `U \ T` into `T`,
and `r` dominates `b` on `T` and is nonnegative elsewhere, then `M v ≤ r` on `U`. -/
theorem reserve_feasible {T U : Finset E} (hTU : T ⊆ U) {P N M : E → E → ℝ} {b r v : E → ℝ}
    (hM : ∀ e ∈ T, ∀ f ∈ T, M e f ≤ P e f - N e f)
    (hMoff : ∀ e ∈ U, e ∉ T → ∀ f ∈ T, M e f ≤ 0)
    (hr : ∀ e ∈ T, b e ≤ r e) (hr0 : ∀ e ∈ U, e ∉ T → 0 ≤ r e)
    (hv0 : ∀ e, 0 ≤ v e) (hvoff : ∀ e, e ∉ T → v e = 0)
    (hv : ∀ e ∈ T, tApp T P v e - tApp T N v e ≤ b e) :
    ∀ e ∈ U, ∑ f ∈ U, M e f * v f ≤ r e := by
  intro e he
  have hsub : ∑ f ∈ U, M e f * v f = ∑ f ∈ T, M e f * v f :=
    (Finset.sum_subset hTU fun f _ hf => by rw [hvoff f hf, mul_zero]).symm
  rw [hsub]
  by_cases heT : e ∈ T
  · refine le_trans ?_ ((hv e heT).trans (hr e heT))
    unfold tApp
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun f hf => by
      rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (hM e heT f hf) (hv0 f)
  · exact (Finset.sum_nonpos fun f hf =>
      mul_nonpos_of_nonpos_of_nonneg (hMoff e he heT f hf) (hv0 f)).trans (hr0 e he heT)

omit [DecidableEq E] in
/-- **A capacity bounds the reserve mass.** If `(∑ y)² ≤ κ yᵀ M y` for `y ≥ 0` and
`M w ≤ r ≤ 1` on `U`, then `∑ w ≤ κ`. -/
theorem mass_le_of_capacity {U : Finset E} {M : E → E → ℝ} {κ : ℝ} {r w : E → ℝ}
    (hcap : (∑ e ∈ U, w e) ^ 2 ≤ κ * ∑ e ∈ U, ∑ f ∈ U, w e * M e f * w f)
    (hw : ∀ e, 0 ≤ w e) (hr1 : ∀ e ∈ U, r e ≤ 1)
    (hMw : ∀ e ∈ U, ∑ f ∈ U, M e f * w f ≤ r e) (hκ : 0 ≤ κ) :
    ∑ e ∈ U, w e ≤ κ := by
  set S := ∑ e ∈ U, w e
  have hQ : ∑ e ∈ U, ∑ f ∈ U, w e * M e f * w f ≤ S := by
    refine Finset.sum_le_sum fun e he => ?_
    calc ∑ f ∈ U, w e * M e f * w f = w e * ∑ f ∈ U, M e f * w f := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ ≤ w e * 1 := mul_le_mul_of_nonneg_left ((hMw e he).trans (hr1 e he)) (hw e)
      _ = w e := mul_one _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => hw e
  have h2 : S ^ 2 ≤ κ * S := hcap.trans (mul_le_mul_of_nonneg_left hQ hκ)
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; exact hκ
  · nlinarith

end PoissonReserve.Paper1
