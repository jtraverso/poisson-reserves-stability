module

public import PoissonReserve.RescueFiniteScalar
public import PoissonReserve.RescueBankInflation
public import PoissonReserve.RescueTimeBounds


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

@[simp] theorem ratCast_real_pow (q : ℚ) (n : ℕ) : ((q ^ n : ℚ) : ℝ) = (q : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp] theorem ratCast_real_sum {I : Type*} (S : Finset I) (f : I → ℚ) :
    ((∑ i ∈ S, f i : ℚ) : ℝ) = ∑ i ∈ S, (f i : ℝ) := by
  exact map_sum (Rat.castHom ℝ) f S

@[simp] theorem ratCast_real_prod {I : Type*} (S : Finset I) (f : I → ℚ) :
    ((∏ i ∈ S, f i : ℚ) : ℝ) = ∏ i ∈ S, (f i : ℝ) := by
  exact map_prod (Rat.castHom ℝ) f S

@[simp] theorem rescueRatHazard_cast (d j : ℕ) :
    (rescueRatHazard d j : ℝ) = repairHazard d j := by
  simp [rescueRatHazard, repairHazard, rescueTransferA]

@[simp] theorem rescueRatSurvival_cast (d j : ℕ) :
    (rescueRatSurvival d j : ℝ) = repairSurvival d j := by
  simp [rescueRatSurvival, repairSurvival]

@[simp] theorem rescueRatGain_cast (d : ℕ) : (rescueRatGain d : ℝ) = R016.gainFactor d := by
  simp [rescueRatGain, R016.gainFactor]

@[simp] theorem rescueRatGate_cast (d j : ℕ) :
    (rescueRatGate d j : ℝ) = repairGateMean d j := by
  simp [rescueRatGate, repairGateMean]

@[simp] theorem rescueRatTrigger_cast (d j : ℕ) :
    (rescueRatTrigger d j : ℝ) = rescueRefinedTrigger d j := by
  simp [rescueRatTrigger, rescueRefinedTrigger]

@[simp] theorem rescueRatAlpha_cast (d j : ℕ) :
    (rescueRatAlpha d j : ℝ) = rescueRefinedAlpha d j 1 := by
  simp [rescueRatAlpha, rescueRefinedAlpha]

@[simp] theorem rescueRatVariance_cast (d j : ℕ) :
    (rescueRatVariance d j : ℝ) = rescueRefinedVariance d j 1 := by
  simp [rescueRatVariance, rescueRefinedVariance]

@[simp] theorem rescueRatMean_cast (d j : ℕ) :
    (rescueRatMean d j : ℝ) = rescueRowMean d j (rescueRefinedTrigger d j) 1 := by
  simp [rescueRatMean, rescueRowMean]

@[simp] theorem rescueRatMarginal_cast (d : ℕ) :
    (rescueRatMarginal d : ℝ) = rescuePathMarginal d 1 := by
  simp only [rescueRatMarginal, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_one, rescuePathMarginal, R016.endpointMarginal]
  ring

@[simp] theorem rescueRatMoment_cast (d r : ℕ) :
    (rescueRatMoment d r : ℝ) = 1 / bankDenominator d r := by
  simp [rescueRatMoment, bankDenominator]

@[simp] theorem rescueRatBank_cast (d j : ℕ) :
    (rescueRatBank d j : ℝ) = rescueBankInflation d (repairSurvival d j) 1 j := by
  simp [rescueRatBank, rescueBankInflation, div_eq_mul_inv]

@[simp] theorem rescueRatProfile_cast (g : ℚ) (j : ℕ) :
    (rescueRatProfile g j : ℝ) = degreeProfile (g : ℝ) j := by
  simp [rescueRatProfile, degreeProfile]

theorem rescue_finite_endpoint_spending (s d j : ℕ) (h : RescueFiniteDomain s d j) :
    rescueBankInflation d (repairSurvival d j) 1 j ^ 2 *
      (rescueRefinedVariance d j 1 * rescueRowMean d j (rescueRefinedTrigger d j) 1 ^ 2) ^ j *
      (rescueFiniteCoefficient s d j : ℝ) ^ 2 ≤
    rescuePathMarginal d 1 ^ (2 * j) * degreeProfile (1 / (400 * (s : ℝ))) j ^ 2 := by
  have hc := (rescue_finite_scalar_check s d j h).2.2.2.2.2
  have hr : ((rescueRatBank d j ^ 2 * (rescueRatVariance d j * rescueRatMean d j ^ 2) ^ j *
      rescueFiniteCoefficient s d j ^ 2 : ℚ) : ℝ) ≤
      ((rescueRatMarginal d ^ (2 * j) * rescueRatProfile (1 / (400 * s : ℚ)) j ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast hc
  simpa using hr

end PoissonReserve.R019
