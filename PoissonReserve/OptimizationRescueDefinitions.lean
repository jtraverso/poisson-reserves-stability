module

public import PoissonReserve.RescueAllScalar


@[expose] public section

namespace PoissonReserve.R020
open R019

/-- Exact endpoint check for the finite refined branch, with an arbitrary denominator. -/
def rescueOptimizedRefinedCheck (C s d j : ℕ) : Prop :=
  rescueRatBank d j ^ 2 * (rescueRatVariance d j * rescueRatMean d j ^ 2) ^ j *
    rescueFiniteCoefficient s d j ^ 2 ≤
  rescueRatMarginal d ^ (2 * j) * rescueRatProfile (1 / (C * s : ℚ)) j ^ 2

instance (C s d j : ℕ) : Decidable (rescueOptimizedRefinedCheck C s d j) := by
  unfold rescueOptimizedRefinedCheck
  infer_instance

def rescueOptimizedCutoff (s : ℕ) : ℕ :=
  match s with
  | 1 => 19
  | 2 => 26
  | 3 => 32
  | 4 => 36
  | 5 => 41
  | 6 => 44
  | 7 => 48
  | 8 => 51
  | 9 => 54
  | 10 => 57
  | 11 => 59
  | 12 => 62
  | 13 => 65
  | 14 => 67
  | 15 => 69
  | 16 => 71
  | 17 => 74
  | 18 => 76
  | 19 => 78
  | 20 => 80
  | 21 => 82
  | 22 => 83
  | 23 => 85
  | 24 => 87
  | 25 => 89
  | 26 => 91
  | _ => 0

/-- The bridge is finite; outside it the explicit coarse loss bound suffices. -/
def RescueOptimizedBridgeDomain (s d j : ℕ) : Prop :=
  RescuePhysicalScalarDomain s d j ∧ s ≤ 26 ∧ d < rescueOptimizedCutoff s ∧
    ¬RescueFiniteDomain s d j

instance (s d j : ℕ) : Decidable (RescueOptimizedBridgeDomain s d j) := by
  unfold RescueOptimizedBridgeDomain
  infer_instance

def rescueRatCoarseTrigger (d j : ℕ) : ℚ :=
  min (1 / ((d : ℚ) - 2 * j + 2)) (3 / (d : ℚ))

def rescueRatCoarseVariance (d j : ℕ) : ℚ := 1 + 3 *
  (rescueRatHazard d j ^ 2 + rescueRatCoarseTrigger d j ^ 2) / (16 * rescueRatGate d j ^ 2)

def rescueRatCoarseMean (d j : ℕ) : ℚ :=
  2 / 9 - 7 * rescueRatHazard d j / 72 + rescueRatCoarseTrigger d j / 36

def rescueOptimizedBridgeCheck (C s d j : ℕ) : Prop :=
  (rescueRatCoarseVariance d j * rescueRatCoarseMean d j ^ 2) ^ j *
    rescueRatProfile (1 / (48 * s : ℚ)) j ^ 2 ≤
  rescueRatMarginal d ^ (2 * j) * rescueRatProfile (1 / (C * s : ℚ)) j ^ 2

instance (C s d j : ℕ) : Decidable (rescueOptimizedBridgeCheck C s d j) := by
  unfold rescueOptimizedBridgeCheck
  infer_instance

end PoissonReserve.R020
