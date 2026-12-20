module

public import PoissonReserve.RescueFiniteLocalCoverage
public import PoissonReserve.RescueFiniteReal
public import PoissonReserve.PhysicalCompression


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem rescue_finite_curvature_data (s d j : ℕ) (h : RescueFiniteDomain s d j) :
    0 ≤ (rescueFiniteTheta d j : ℝ) ∧ (rescueFiniteTheta d j : ℝ) < 1 ∧
    2*(s : ℝ)+2 ≤ rescueFiniteDegree s d j ∧
    2*(s : ℝ) ≤ (rescueFiniteDegree s d j : ℝ)*(1-(rescueFiniteTheta d j : ℝ)) := by
  have hc := rescue_finite_scalar_check s d j h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast hc.1
  · exact_mod_cast hc.2.1
  · exact_mod_cast hc.2.2.1
  · exact_mod_cast hc.2.2.2.1

theorem rescue_finite_time_le_one (s d j : ℕ) (h : RescueFiniteDomain s d j) :
    (rescueRatTime d j : ℝ) ≤ 1 := by
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast h.2.2.1
  have hj : (2 : ℝ) ≤ j := by exact_mod_cast h.2.2.2.2.2.2.1
  have hq := repairSurvival_bounds d j hd hj
  have hg := repairGateMean_bounds d j hd hj
  simp only [rescueRatTime, Rat.cast_div, rescueRatSurvival_cast, rescueRatGate_cast]
  apply (div_le_one (by linarith : 0 < repairGateMean d j)).mpr
  unfold repairGateMean
  linarith

theorem rescue_finite_local_bound (s d j : ℕ) (t : ℝ)
    (h : RescueFiniteDomain s d j) (ht : 0 ≤ t) (hupper : t ≤ (rescueRatTime d j : ℝ)) :
    LocalIncidenceBudgetBound t (rescueFiniteTheta d j : ℝ) := by
  exact localIncidenceBudgetBound_of_upper_time t (rescueRatTime d j) _ ht hupper
    (rescue_finite_time_le_one s d j h)
    (rescueFiniteLocalCheck_real d j (rescue_finite_local_check s d j h))

variable {E B R : Type*} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    [Fintype R] [DecidableEq R]

/-- The finite rational table is connected to the actual physical sampler and all activities. -/
theorem rescue_finite_curvature_profile (net : PhysicalIncidence E B R) (d j : ℕ) (t : ℝ)
    (h : RescueFiniteDomain (Fintype.card B) d j) (ht : 0 ≤ t)
    (hupper : t ≤ (rescueRatTime d j : ℝ)) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (generatingPolynomial (physicalWeight net t) (physicalOutput net) b).coeff j ≤
      ((((3+t)/18)*(∑ e, b e))^j/(Nat.factorial j : ℝ)) *
        degreeProfile (1/(rescueFiniteDegree (Fintype.card B) d j : ℝ)) j := by
  have hc := rescue_finite_curvature_data (Fintype.card B) d j h
  exact physical_profile_of_local net t ht
    (hupper.trans (rescue_finite_time_le_one _ d j h)) _ _
    (rescue_finite_local_bound _ d j t h ht hupper) hc.1 hc.2.2.1 hc.2.2.2 b hb j
    h.2.2.2.2.2.2.2.1

end PoissonReserve.R019
