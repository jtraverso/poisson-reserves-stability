module

public import PoissonReserve.RescueSelectedBaseProfiles
public import PoissonReserve.SmallProfileAlgebra
public import PoissonReserve.RepairAllScalar


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- The concrete comparison sampler has the exact base profile spent by the
repair certificate, including the exceptional one- and two-block cases. -/
theorem repair_selected_base_profile (net : PhysicalIncidence E B R)
    (d j : ℕ) (hs : 1≤Fintype.card B) (hj : 2≤j) (hjs : j≤2*Fintype.card B)
    (u : ℝ) (hu : 0≤u) (hu1 : u≤1) (b : E→ℝ) (hb : ∀e,0≤b e) :
    (j.factorial : ℝ)*(generatingPolynomial (physicalWeight net u) (physicalOutput net) b).coeff j ≤
      ((((3+u)/18)*(∑e,b e))^j)*degreeProfile (repairBaseProfile (Fintype.card B) d) j := by
  have hsum : 0≤∑e,b e := Finset.sum_nonneg (fun e _=>hb e)
  have hp : 0≤((3+u)/18)*(∑e,b e) := by positivity
  by_cases hs1 : Fintype.card B=1
  · have hj2 : j=2 := by omega
    subst j
    have hh := physical_one_block_degree_two net u hu hu1 hs1 b hb
    norm_num [repairBaseProfile,hs1,degreeProfile,Finset.prod_range_succ,Nat.factorial]
    simpa only [mul_comm] using hh
  · by_cases hsmall : Fintype.card B=2 ∧ d=7
    · obtain ⟨hs2,rfl⟩ := hsmall
      have hjcases : j=2 ∨ j=3 ∨ j=4 := by omega
      rcases hjcases with rfl | rfl | rfl
      · have hh := physical_degree_two net u hu hu1 hs b hb
        have hres := degreeTwo_reserve_lower u 2 hu hu1 (by norm_num)
        rw [hs2] at hh
        have hc : 1-(1/2-3*degreeTwoParameter u-degreeTwoParameter u^2)/(2*2)≤
            degreeProfile (1/48) 2 := by
          norm_num [degreeProfile,Finset.prod_range_succ] at hres ⊢
          linarith
        have ht := hh.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
        simpa [repairBaseProfile,hs2,Nat.factorial,mul_comm] using ht
      · have hh := physical_two_block_degree_three net hs2 u hu hu1 b hb
        have ht := hh.trans (mul_le_mul_of_nonneg_right small_profiles_below_degree_factors.1
          (pow_nonneg hp 3))
        simpa [repairBaseProfile,hs2,Nat.factorial,mul_comm] using ht
      · have hh := physical_two_block_degree_four net hs2 u hu hu1 b hb
        have ht := hh.trans (mul_le_mul_of_nonneg_right small_profiles_below_degree_factors.2
          (pow_nonneg hp 4))
        simpa [repairBaseProfile,hs2,Nat.factorial,mul_comm] using ht
    · have hh := physical_profile_48 net u hu hu1 hs b hb j hjs
      simpa only [repairBaseProfile,ite_eq_right hs1,ite_eq_right hsmall] using hh

end PoissonReserve.R019
