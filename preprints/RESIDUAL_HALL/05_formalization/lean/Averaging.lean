import CycleProjection
import PoissonReserve.ArrayCurvatureProfile

noncomputable section
namespace ResidualHall.Extension
open PoissonReserve PoissonReserve.R019 Finset Polar
set_option maxHeartbeats 2400000

variable {s : ℕ} [NeZero s]

/-- At the sampler parameters used for all numerical budgets, (10) is a theorem. -/
theorem sampler48 (T : Finset (Idx 48)) :
    inclusionMass Private.rescue Private.spent T =
      privateLaw 191 (rate 191) (rate 191-1/8) (alpha 191/16) T := by
  have a : alpha 191 = Private.clock := by norm_num [alpha,Private.clock]
  have z : rate 191 = Private.z := by norm_num [rate,alpha,Private.z]
  rw [Private.integrated_law,a,z]
  rfl

/-- The second probability space is the conditional law given all proposals.
The pinning relation is (14). -/
theorem lemma61 {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
    (p : Ω → ℝ) (X : Ω → Finset (Idx s)) (c : Ψ → ℝ) (Y : Ψ → Finset (Idx s))
    (hc : probabilityWeights c) (z r : ℝ) (hz : 0 < z)
    (hr : 0 ≤ r) (rare : (s:ℝ)*r < 1)
    (pin : ∀ A, inclusionMass p X A = z^A.card * kept c Y A)
    (reject : ∀ i, 1 - kept c Y {i} ≤ r) :
    (∀ j, j+2 ≤ s → Live (inclusionMass p X) (j+2) ∧ Good (inclusionMass p X) j) ∧
    (Cyclic (inclusionMass p X) → ∀ x : Idx s → ℝ, (∀ i, 0 ≤ x i) → ∀ j, j ≤ s →
      homogeneousMoment p X j x ≤
        (∑ w, p w * ((X w).card.choose j : ℝ)) * ((∑ i, x i)/s)^j) := by
  have one : kept c Y ∅ = 1 := by simp [kept,hc.2]
  have drop := loss c Y hc.1 hc.2 reject
  constructor
  · intro j hj
    exact signature _ _ z r hz hr (by simpa [Idx] using rare) pin one drop j
      (by simpa [Idx] using hj)
  intro cy x hx j hj
  have e := all_degrees _ cy _ _ _ hz hr rare pin one drop x hx j hj
  rw [arrayCoefficient_inclusionMass,arrayCoefficient_inclusionMass,mul_comm] at e
  have unit : homogeneousMoment p X j (fun _ => 1) = ∑ w, p w * ((X w).card.choose j : ℝ) := by
    simp [homogeneousMoment,monomial,card_powersetCard]
  rwa [unit] at e

end ResidualHall.Extension
