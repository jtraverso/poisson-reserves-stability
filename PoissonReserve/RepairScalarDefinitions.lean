module

public import PoissonReserve.RepairTransferPolynomials
public import PoissonReserve.RescueParameterBounds


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

def repairEta (d j : ℝ) : ℝ := 4 * repairSurvival d j / (3 + repairSurvival d j)
def repairSecondGate (d j : ℝ) : ℝ := (3 + repairSurvival d j ^ 2) / 4
def repairComparatorMean (d j h : ℝ) : ℝ := (3 + repairEta d j * h) / 18
def repairIntensitySquare (d j h : ℝ) : ℝ := repairSecondGate d j * repairComparatorMean d j h ^ 2

def repairNormalizedCost (d : ℝ) (j : ℕ) (h : ℝ) : ℝ :=
  (repairSecondGate d j * (repairComparatorMean d j h / R016.redirectionMarginal d h) ^ 2) ^ j

theorem repair_transfer_denominator_pos (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    0 < repairTransferDenominator d j := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hA : 0 < rescueTransferA d j := by unfold rescueTransferA; nlinarith
  have hB : 0 < repairTransferB d j := by
    unfold repairTransferB rescueTransferA
    nlinarith
  have hG : 0 < rescueTransferG d j := by
    unfold rescueTransferG rescueTransferA
    nlinarith
  have hV : 0 < repairTransferV d j := by unfold repairTransferV; positivity
  unfold repairTransferDenominator
  positivity

theorem repair_intensity_rational (d j : ℝ)
    (hA : rescueTransferA d j ≠ 0) (hG : rescueTransferG d j ≠ 0) :
    repairIntensitySquare d j 1 =
      (3 * rescueTransferA d j ^ 2 + repairTransferB d j ^ 2) * repairTransferV d j ^ 2 /
        (1296 * rescueTransferA d j ^ 2 * rescueTransferG d j ^ 2) := by
  have hq : repairSurvival d j = repairTransferB d j / rescueTransferA d j := by
    unfold repairSurvival repairHazard repairTransferB
    field_simp
    ring
  have he : repairEta d j = 4 * repairTransferB d j / rescueTransferG d j := by
    unfold repairEta
    rw [hq]
    have hGid : rescueTransferG d j = 3 * rescueTransferA d j + repairTransferB d j := by
      unfold rescueTransferG repairTransferB
      ring
    rw [hGid]
    field_simp
  unfold repairIntensitySquare repairSecondGate repairComparatorMean
  rw [hq, he]
  unfold repairTransferV
  field_simp
  ring

theorem repair_endpoint_marginal_rational (d : ℝ) (hd : d ≠ 0) (hd2 : d - 2 ≠ 0) :
    R016.endpointMarginal d = repairTransferR d / (144 * d * (d - 2)) := by
  unfold R016.endpointMarginal repairTransferR
  field_simp
  ring

theorem repair_ratio_identity (d j : ℝ) (hd : 5 ≤ d) (hj : 2 ≤ j) :
    R016.endpointMarginal d ^ 2 / repairIntensitySquare d j 1 =
      repairTransferNumerator d j / repairTransferDenominator d j := by
  have hd0 : d ≠ 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by linarith
  have hA : rescueTransferA d j ≠ 0 := by unfold rescueTransferA; nlinarith
  have hG : rescueTransferG d j ≠ 0 := by unfold rescueTransferG rescueTransferA; nlinarith
  have hden := ne_of_gt (repair_transfer_denominator_pos d j hd hj)
  rw [repair_endpoint_marginal_rational d hd0 hd2, repair_intensity_rational d j hA hG]
  unfold repairTransferNumerator repairTransferDenominator at *
  field_simp
  ring

theorem repair_transfer_quotient_bound (d j budget scale : ℝ)
    (hd : 5 ≤ d) (hj : 2 ≤ j) (hscale : 0 < scale)
    (hcert : 0 ≤ repairTransferDifference d j budget scale) :
    1 - budget * j / scale ≤ R016.endpointMarginal d ^ 2 / repairIntensitySquare d j 1 := by
  rw [repair_ratio_identity d j hd hj]
  have hden := repair_transfer_denominator_pos d j hd hj
  apply (le_div_iff₀ hden).mpr
  apply (mul_le_mul_iff_right₀ hscale).mp
  have heq : scale * ((1 - budget * j / scale) * repairTransferDenominator d j) =
      (scale - budget * j) * repairTransferDenominator d j := by field_simp
  rw [heq]
  unfold repairTransferDifference at hcert
  linarith

end PoissonReserve.R019
