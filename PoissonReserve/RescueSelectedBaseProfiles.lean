module

public import PoissonReserve.PhysicalSmallCoefficients
public import PoissonReserve.DegreeTwoPhysical
public import PoissonReserve.RescueFiniteProfile
public import PoissonReserve.RescueTiltedTime


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem degreeTwoParameter_monotone (u v : ℝ) (hu : 0≤u) (huv : u≤v) :
    degreeTwoParameter u≤degreeTwoParameter v := by
  have hv : 0≤v := hu.trans huv
  unfold degreeTwoParameter
  apply (div_le_div_iff₀ (by positivity : 0<2*(3+u)) (by positivity : 0<2*(3+v))).2
  nlinarith

theorem degreeTwo_factor_monotone (u v s : ℝ) (hu : 0≤u) (huv : u≤v) (hs : 0<s) :
    1-(1/2-3*degreeTwoParameter u-degreeTwoParameter u^2)/(2*s) ≤
      1-(1/2-3*degreeTwoParameter v-degreeTwoParameter v^2)/(2*s) := by
  have hm := degreeTwoParameter_monotone u v hu huv
  have hu0 : 0≤degreeTwoParameter u := by unfold degreeTwoParameter; positivity
  have hv0 : 0≤degreeTwoParameter v := hu0.trans hm
  have hsq := pow_le_pow_left₀ hu0 hm 2
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem rescue_finite_time_nonneg (s d j : ℕ) (h : RescueFiniteDomain s d j) :
    0≤(rescueRatTime d j : ℝ) := by
  have hd : (5:ℝ)≤d := by exact_mod_cast h.2.2.1
  have hj : (2:ℝ)≤j := by exact_mod_cast h.2.2.2.2.2.2.1
  have hq := repairSurvival_bounds d j hd hj
  have hg := repairGateMean_bounds d j hd hj
  simp only [rescueRatTime,Rat.cast_div,rescueRatSurvival_cast,rescueRatGate_cast]
  exact div_nonneg (by linarith) (by linarith)

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- The actual finite sampler satisfies exactly the coefficient chosen in the
683-case scalar certificate, including degree two and the small block cases. -/
theorem rescue_finite_selected_profile (net : PhysicalIncidence E B R) (d j : ℕ) (u : ℝ)
    (h : RescueFiniteDomain (Fintype.card B) d j) (hu : 0≤u)
    (hupper : u≤(rescueRatTime d j : ℝ)) (b : E→ℝ) (hb : ∀e,0≤b e) :
    (j.factorial : ℝ)*(generatingPolynomial (physicalWeight net u) (physicalOutput net) b).coeff j ≤
      ((((3+u)/18)*(∑e,b e))^j)*(rescueFiniteCoefficient (Fintype.card B) d j : ℝ) := by
  have hu1 := hupper.trans (rescue_finite_time_le_one _ d j h)
  have hs := h.1
  have hj := h.2.2.2.2.2.2.1
  have hjs := h.2.2.2.2.2.2.2.1
  by_cases hs1 : Fintype.card B=1
  · have hj2 : j=2 := by omega
    subst j
    have hc : (rescueFiniteCoefficient (Fintype.card B) d 2 : ℝ)=3/4 := by
      simp [rescueFiniteCoefficient,hs1]
    rw [hc]
    norm_num [Nat.factorial]
    simpa only [mul_comm] using physical_one_block_degree_two net u hu hu1 hs1 b hb
  · by_cases hj2 : j=2
    · subst j
      have hc : (rescueFiniteCoefficient (Fintype.card B) d 2 : ℝ)=
          1-(1/2-3*degreeTwoParameter (rescueRatTime d 2 : ℝ)-degreeTwoParameter (rescueRatTime d 2 : ℝ)^2)/
            (2*(Fintype.card B : ℝ)) := by
        simp [rescueFiniteCoefficient,hs1,degreeTwoParameter]
      rw [hc]
      norm_num [Nat.factorial]
      have hh := physical_degree_two net u hu hu1 hs b hb
      have hmono := degreeTwo_factor_monotone u (rescueRatTime d 2 : ℝ) (Fintype.card B) hu hupper
        (by exact_mod_cast (show 0<Fintype.card B by omega))
      have hm := mul_le_mul_of_nonneg_right hmono (sq_nonneg (((3+u)/18)*(∑e,b e)))
      exact hh.trans (by simpa only [mul_comm] using hm)
    · by_cases hthree : Fintype.card B=2 ∧ d=7 ∧ j=3
      · obtain ⟨hs2,rfl,rfl⟩ := hthree
        have hc : (rescueFiniteCoefficient (Fintype.card B) 7 3 : ℝ)=27/32 := by
          simp [rescueFiniteCoefficient,hs2]
        rw [hc]
        norm_num [Nat.factorial]
        simpa only [mul_comm] using physical_two_block_degree_three net hs2 u hu hu1 b hb
      · by_cases hfour : Fintype.card B=2 ∧ d=7 ∧ j=4
        · obtain ⟨hs2,rfl,rfl⟩ := hfour
          have hc : (rescueFiniteCoefficient (Fintype.card B) 7 4 : ℝ)=243/512 := by
            simp [rescueFiniteCoefficient,hs2]
          rw [hc]
          norm_num [Nat.factorial]
          simpa only [mul_comm] using physical_two_block_degree_four net hs2 u hu hu1 b hb
        · have hc : (rescueFiniteCoefficient (Fintype.card B) d j : ℝ)=
              degreeProfile (1/(rescueFiniteDegree (Fintype.card B) d j : ℝ)) j := by
            simp [rescueFiniteCoefficient,hs1,hj2,hthree,hfour]
          rw [hc]
          have hh := rescue_finite_curvature_profile net d j u h hu hupper b hb
          have hm := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤j.factorial by positivity)
          have hfact : (j.factorial : ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
          convert hm using 1
          field_simp

/-- A convenient exact 48s base profile for the coarse comparison. -/
theorem physical_profile_48 (net : PhysicalIncidence E B R)
    (u : ℝ) (hu : 0≤u) (hu1 : u≤1) (hs : 1≤Fintype.card B)
    (b : E→ℝ) (hb : ∀e,0≤b e) (j : ℕ) (hj : j≤2*Fintype.card B) :
    (j.factorial : ℝ)*(generatingPolynomial (physicalWeight net u) (physicalOutput net) b).coeff j ≤
      ((((3+u)/18)*(∑e,b e))^j)*degreeProfile (1/(48*(Fintype.card B : ℝ))) j := by
  have hsR : (1:ℝ)≤Fintype.card B := by exact_mod_cast hs
  have hh := physical_profile_of_local net u hu hu1 (48*(Fintype.card B : ℝ)) (241/252)
    (by intro i k o z y v q hadm; exact R018.conditional_incidence_budget i k o z y v q u hu hu1 hadm)
    (by norm_num) (by linarith) (by nlinarith) b hb j hj
  have hm := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤j.factorial by positivity)
  have hfact : (j.factorial : ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  convert hm using 1
  field_simp

end PoissonReserve.R019
