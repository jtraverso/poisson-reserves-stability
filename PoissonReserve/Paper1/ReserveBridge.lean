module

public import PoissonReserve.Paper1.CreditContraction
public import PoissonReserve.Paper1.NeumannReserve

/-!
# P3: the Neumann reserve is a feasible credit reserve

At a pinned set `A` with capacity `κ`, a safe set `T ⊆ Aᶜ` with Neumann data for the private
indicator, `M_A ≤ P - N` on `T` and `M_A ≤ 0` from `Aᶜ \ T` into `T`, give a vector `v ≥ 0`
with `M_A v ≤ 1_P` on `Aᶜ` (the reserve of `CreditState`) whose mass dominates every
truncated Neumann iterate. Mass lower bounds therefore only need to be proved for the iterates.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem reserve_of_neumann (q : Finset E → ℝ) (A : Finset E) (κ : ℝ) (hκ : 0 < κ)
    (hcap : Capacity q A κ) (Pr T : Finset E) (hT : T ⊆ Aᶜ) (P Pinv N : E → E → ℝ)
    (hd : NeumannData T P Pinv N (privInd Pr))
    (hM : ∀ e ∈ T, ∀ f ∈ T, condMatrix q A e f ≤ P e f - N e f)
    (hMoff : ∀ e ∈ Aᶜ, e ∉ T → ∀ f ∈ T, condMatrix q A e f ≤ 0) :
    ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * v f) ≤ privInd Pr e) ∧
      (∀ k, ∑ e ∈ T, neumannIter T Pinv N (privInd Pr) k e ≤ ∑ e ∈ Aᶜ, v e) := by
  have hb0 : ∀ e, 0 ≤ privInd Pr e := fun e => by unfold privInd; split_ifs <;> norm_num
  have hb1 : ∀ e, privInd Pr e ≤ 1 := fun e => by unfold privInd; split_ifs <;> norm_num
  set w := neumannIter T Pinv N (privInd Pr)
  have hsumT : ∀ u : E → ℝ, (∀ e, e ∉ T → u e = 0) → ∑ e ∈ Aᶜ, u e = ∑ e ∈ T, u e :=
    fun u hu => (Finset.sum_subset hT fun e _ he => hu e he).symm
  have hwf : ∀ k, ∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * w k f) ≤ privInd Pr e := fun k =>
    reserve_feasible hT hM hMoff (fun e _ => le_rfl) (fun e _ _ => hb0 e)
      (neumannIter_nonneg hd k) (fun e he => neumannIter_off k e he)
      (fun e he => neumannIter_feasible hd k e he)
  have hB : ∀ k, ∑ e ∈ T, w k e ≤ κ := by
    intro k
    rw [← hsumT _ fun e he => neumannIter_off k e he]
    exact mass_le_of_capacity (hcap _ (neumannIter_nonneg hd k)) (neumannIter_nonneg hd k)
      (fun e _ => hb1 e) (hwf k) hκ.le
  obtain ⟨v, hv0, hvoff, hvw, hv⟩ := neumann_limit hd κ hB
  refine ⟨v, hv0, reserve_feasible hT hM hMoff (fun e _ => le_rfl) (fun e _ _ => hb0 e) hv0
    hvoff hv, fun k => ?_⟩
  rw [hsumT v hvoff]
  exact Finset.sum_le_sum fun e _ => hvw k e

end PoissonReserve.Paper1
