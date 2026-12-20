module

public import PoissonReserve.Paper1.MassBounds

/-!
# P3: even and odd returns of the Neumann reserve (R036, R037, R038 §1)

`δ_k = v_{k+1} - v_k = D^k v₀` with `D = P⁻¹N` on the safe set. A *unit* is a pair of disjoint
coordinate sets `Out ⊆ T`, `In ⊆ T` such that every two steps multiply the `Out`-mass by `ρ` and
every odd step returns `λ` times the `Out`-mass through `In` (`returns_ge`). Summing over units
with disjoint `Out` and disjoint `In` gives, for every truncation `m`,

`W_{2m+2} ≥ W₁ + Σ_j (1 + λ_j) (ρ_j + … + ρ_j^m) S_j(v₀)`,

and in the limit the coefficients `(1 + λ) ρ / (1 - ρ)`, i.e. `K`, `Kplus`, `Ksib` of R037–R038.
-/

@[expose] public section


set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
open Filter Topology
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
variable (net : RedirectionIncidence E B) (A : Finset E) (c : ℝ)

/-- `D u = P⁻¹ N u` on the safe set, zero elsewhere. -/
def dOp (u : E → ℝ) : E → ℝ := fun e =>
  if e ∈ safeSet net A then
    tApp (safeSet net A) (pairPinv net (safeSet net A))
      (fun f => tApp (safeSet net A) (incN net c) u f) e
  else 0

/-- Successive differences of the iterates. -/
def delta (k : ℕ) : E → ℝ := fun e => resIter net A c (k + 1) e - resIter net A c k e

theorem resIter_zero (e : E) : resIter net A c 0 e = 0 := rfl

theorem resIter_succ (k : ℕ) (e : E) :
    resIter net A c (k + 1) e = if e ∈ safeSet net A then
      tApp (safeSet net A) (pairPinv net (safeSet net A))
        (fun f => privInd (privEdges net) f +
          tApp (safeSet net A) (incN net c) (resIter net A c k) f) e else 0 := rfl

theorem delta_zero : delta net A c 0 = resIter net A c 1 := by
  funext e; simp [delta, resIter_zero]

theorem delta_succ (k : ℕ) : delta net A c (k + 1) = dOp net A c (delta net A c k) := by
  funext e
  unfold delta dOp
  rw [resIter_succ, resIter_succ]
  split_ifs with he
  · unfold tApp
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun g _ => by ring
  · simp

theorem delta_nonneg (hc : 0 ≤ c) (k : ℕ) (e : E) : 0 ≤ delta net A c k e :=
  sub_nonneg.2 (neumannIter_mono (neumannData_safe net A (privEdges net) c hc) k e)

theorem dOp_nonneg (hc : 0 ≤ c) {u : E → ℝ} (hu : ∀ e, 0 ≤ u e) (e : E) :
    0 ≤ dOp net A c u e := by
  have hd := neumannData_safe net A (privEdges net) c hc
  unfold dOp
  split_ifs with he
  · exact tApp_nonneg (hd.pinv_nonneg e he) fun f hf =>
      tApp_nonneg (hd.n_nonneg f hf) fun g _ => hu g
  · exact le_rfl

/-- Mass of `D u`: column sums of `P⁻¹` against `N u`. -/
theorem sum_dOp (u : E → ℝ) :
    ∑ e ∈ safeSet net A, dOp net A c u e =
      ∑ f ∈ safeSet net A, (2 - unp net (safeSet net A) f) *
        tApp (safeSet net A) (incN net c) u f := by
  rw [← sum_tApp]
  exact Finset.sum_congr rfl fun e he => by simp [dOp, he]

theorem sum_disjoint_le {ι : Type*} {J : Finset ι} {S : ι → Finset E} {T : Finset E}
    (hS : ∀ j ∈ J, S j ⊆ T) (hd : (J : Set ι).PairwiseDisjoint S) (F : E → ℝ)
    (hF : ∀ e ∈ T, 0 ≤ F e) : ∑ j ∈ J, ∑ e ∈ S j, F e ≤ ∑ e ∈ T, F e := by
  rw [← Finset.sum_biUnion hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hS)
    fun e he _ => hF e he

section units
variable {ι : Type*} (J : Finset ι) (Out In : ι → Finset E) (ρ lam : ι → ℝ)

/-- What a family of return units must satisfy. -/
structure ReturnUnits : Prop where
  out_sub : ∀ j ∈ J, Out j ⊆ safeSet net A
  in_sub : ∀ j ∈ J, In j ⊆ safeSet net A
  out_disj : (J : Set ι).PairwiseDisjoint Out
  in_disj : (J : Set ι).PairwiseDisjoint In
  rho_nonneg : ∀ j ∈ J, 0 ≤ ρ j
  lam_nonneg : ∀ j ∈ J, 0 ≤ lam j
  ret : ∀ j ∈ J, ∀ u : E → ℝ, (∀ e, 0 ≤ u e) →
    ρ j * ∑ h ∈ Out j, u h ≤ ∑ h ∈ Out j, dOp net A c (dOp net A c u) h
  odd : ∀ j ∈ J, ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
    lam j * ∑ h ∈ Out j, w h ≤
      ∑ e ∈ In j, (2 - unp net (safeSet net A) e) * tApp (safeSet net A) (incN net c) w e

variable {net A c J Out In ρ lam}

theorem ReturnUnits.even (hU : ReturnUnits net A c J Out In ρ lam) (hc : 0 ≤ c) (j : ι)
    (hj : j ∈ J) (k : ℕ) :
    ρ j ^ k * ∑ h ∈ Out j, resIter net A c 1 h ≤ ∑ h ∈ Out j, delta net A c (2 * k) h := by
  induction k with
  | zero => simp [delta_zero]
  | succ k ih =>
    have h2 : delta net A c (2 * (k + 1)) =
        dOp net A c (dOp net A c (delta net A c (2 * k))) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, delta_succ, delta_succ]
    rw [h2, pow_succ]
    have := hU.ret j hj _ (delta_nonneg net A c hc (2 * k))
    have hρ := hU.rho_nonneg j hj
    calc ρ j ^ k * ρ j * ∑ h ∈ Out j, resIter net A c 1 h
        = ρ j * (ρ j ^ k * ∑ h ∈ Out j, resIter net A c 1 h) := by ring
      _ ≤ ρ j * ∑ h ∈ Out j, delta net A c (2 * k) h := mul_le_mul_of_nonneg_left ih hρ
      _ ≤ _ := this

theorem ReturnUnits.step (hU : ReturnUnits net A c J Out In ρ lam) (hc : 0 ≤ c) (k : ℕ) :
    ∑ j ∈ J, (1 + lam j) * ∑ h ∈ Out j, delta net A c k h ≤
      ∑ e ∈ safeSet net A, delta net A c k e + ∑ e ∈ safeSet net A, delta net A c (k + 1) e := by
  have h1 : ∑ j ∈ J, ∑ h ∈ Out j, delta net A c k h ≤ ∑ e ∈ safeSet net A, delta net A c k e :=
    sum_disjoint_le hU.out_sub hU.out_disj _ fun e _ => delta_nonneg net A c hc k e
  have hd := neumannData_safe net A (privEdges net) c hc
  have hN0 : ∀ e ∈ safeSet net A, 0 ≤ (2 - unp net (safeSet net A) e) *
      tApp (safeSet net A) (incN net c) (delta net A c k) e := fun e he =>
    mul_nonneg (by linarith [unp_le_one net (safeSet net A) e])
      (tApp_nonneg (hd.n_nonneg e he) fun g _ => delta_nonneg net A c hc k g)
  have h2 : ∑ j ∈ J, lam j * ∑ h ∈ Out j, delta net A c k h ≤
      ∑ e ∈ safeSet net A, delta net A c (k + 1) e := by
    rw [delta_succ, sum_dOp]
    refine le_trans (Finset.sum_le_sum fun j hj =>
      hU.odd j hj _ (delta_nonneg net A c hc k)) ?_
    exact sum_disjoint_le hU.in_sub hU.in_disj _ hN0
  have : ∑ j ∈ J, (1 + lam j) * ∑ h ∈ Out j, delta net A c k h =
      ∑ j ∈ J, ∑ h ∈ Out j, delta net A c k h +
        ∑ j ∈ J, lam j * ∑ h ∈ Out j, delta net A c k h := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  linarith

theorem resIter_add (k : ℕ) :
    ∑ e ∈ safeSet net A, resIter net A c (k + 1) e =
      ∑ e ∈ safeSet net A, resIter net A c k e + ∑ e ∈ safeSet net A, delta net A c k e := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by simp [delta]

/-- **Truncated returns.** -/
theorem returns_ge (hU : ReturnUnits net A c J Out In ρ lam) (hc : 0 ≤ c) (m : ℕ) :
    ∑ e ∈ safeSet net A, resIter net A c 2 e +
      ∑ j ∈ J, (1 + lam j) * (∑ k ∈ Finset.range m, ρ j ^ (k + 1)) *
        ∑ h ∈ Out j, resIter net A c 1 h ≤
      ∑ e ∈ safeSet net A, resIter net A c (2 * m + 2) e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := hU.step hc (2 * m + 2)
    have he : ∀ j ∈ J, (1 + lam j) * ρ j ^ (m + 1) * ∑ h ∈ Out j, resIter net A c 1 h ≤
        (1 + lam j) * ∑ h ∈ Out j, delta net A c (2 * m + 2) h := by
      intro j hj
      have := hU.even hc j hj (m + 1)
      rw [show 2 * (m + 1) = 2 * m + 2 by ring] at this
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left this (by linarith [hU.lam_nonneg j hj])
    have hsum := Finset.sum_le_sum he
    have e1 : ∑ j ∈ J, (1 + lam j) * (∑ k ∈ Finset.range (m + 1), ρ j ^ (k + 1)) *
          ∑ h ∈ Out j, resIter net A c 1 h =
        ∑ j ∈ J, (1 + lam j) * (∑ k ∈ Finset.range m, ρ j ^ (k + 1)) *
          ∑ h ∈ Out j, resIter net A c 1 h +
        ∑ j ∈ J, (1 + lam j) * ρ j ^ (m + 1) * ∑ h ∈ Out j, resIter net A c 1 h := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_range_succ]; ring
    have e2 := resIter_add (net := net) (A := A) (c := c) (2 * m + 2)
    have e3 := resIter_add (net := net) (A := A) (c := c) (2 * m + 2 + 1)
    rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 1 + 1 by ring, e3, e2, e1]
    linarith

/-- **Infinite returns.** Any reserve dominating all iterates has mass at least
`W₁ + Σ_j (1 + λ_j) ρ_j / (1 - ρ_j) S_j(v₀)`. -/
theorem returns_limit (hU : ReturnUnits net A c J Out In ρ lam) (hc : 0 ≤ c)
    (hρ1 : ∀ j ∈ J, ρ j < 1) (V : ℝ)
    (hV : ∀ k, ∑ e ∈ safeSet net A, resIter net A c k e ≤ V) :
    ∑ e ∈ safeSet net A, resIter net A c 2 e +
      ∑ j ∈ J, (1 + lam j) * (ρ j / (1 - ρ j)) * ∑ h ∈ Out j, resIter net A c 1 h ≤ V := by
  have hlim : Tendsto (fun m => ∑ e ∈ safeSet net A, resIter net A c 2 e +
      ∑ j ∈ J, (1 + lam j) * (∑ k ∈ Finset.range m, ρ j ^ (k + 1)) *
        ∑ h ∈ Out j, resIter net A c 1 h) atTop
      (𝓝 (∑ e ∈ safeSet net A, resIter net A c 2 e +
        ∑ j ∈ J, (1 + lam j) * (ρ j / (1 - ρ j)) * ∑ h ∈ Out j, resIter net A c 1 h)) := by
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun j hj => ?_)
    refine ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
    have hg := (hasSum_geometric_of_lt_one (hU.rho_nonneg j hj) (hρ1 j hj)).mul_left (ρ j)
    have : ρ j / (1 - ρ j) = ρ j * (1 - ρ j)⁻¹ := div_eq_mul_inv _ _
    rw [this]
    simpa [pow_succ, mul_comm] using hg.tendsto_sum_nat
  exact le_of_tendsto' hlim fun m => (returns_ge hU hc m).trans (hV _)

end units

end PoissonReserve.Paper1
