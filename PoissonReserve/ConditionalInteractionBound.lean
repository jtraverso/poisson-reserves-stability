module

public import PoissonReserve.GlobalConditionalBudget


@[expose] public section

noncomputable section

open scoped BigOperators

namespace PoissonReserve.R019

open PoissonReserve.R018

theorem oo_ii_absolute_bound (O D : ℝ) (hO : 0 ≤ O) (hD : 0 ≤ D) (hD1 : D ≤ 1) :
    |(1+O)*(1-D)-1| ≤ O+D := by
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hO hD, mul_nonneg hO (sub_nonneg.mpr hD1)]

theorem oi_oi_absolute_identity (C C' : ℝ) (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    |(1+C)*(1+C')-1| = C+C'+C*C' := by
  have hid : (1+C)*(1+C')-1 = C+C'+C*C' := by ring
  rw [hid, abs_of_nonneg (by positivity)]

theorem conditionalII_le_one (i : PinType) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    conditionalII i h ≤ 1 := by
  apply le_trans (conditionalII_bounds i h h0 h1).2
  fin_cases i <;> norm_num [endpointII]

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

def edgeWeight (net : RedirectionIncidence E B) (A : Finset E) (e : E) : ℝ :=
  (optimizedWeight (blockPinType net.source net.requester A (net.source e)) : ℝ)

omit [Fintype E] [Fintype B] [DecidableEq E] in
theorem edgeWeight_bounds (net : RedirectionIncidence E B) (A : Finset E) (e : E) :
    0 < edgeWeight net A e ∧ edgeWeight net A e ≤ 1 := by
  unfold edgeWeight
  constructor
  · exact_mod_cast (optimized_weight_bounds _).1
  · exact_mod_cast (optimized_weight_bounds _).2

def sharedInteractionNumerator (net : RedirectionIncidence E B) (h : ℝ)
    (A : Finset E) (e f : E) (b : B) : ℝ :=
  let i := blockPinType net.source net.requester A (net.source e)
  let j := blockPinType net.source net.requester A b
  (if net.source f = net.source e then conditionalOO i h * edgeWeight net A e else 0) +
  (if net.requester f = some (net.source e) ∧ net.source f ≠ b then conditionalOI i h else 0) +
  (if net.requester f = some (net.source e) ∧ net.source f = b then
    (conditionalOI i h + conditionalOI j h + conditionalOI i h * conditionalOI j h) *
      (optimizedWeight j : ℝ) else 0) +
  (if net.source f = b ∧ net.requester f ≠ some (net.source e) then
    conditionalOI j h * (optimizedWeight j : ℝ) else 0) +
  (if net.requester f = some b then conditionalII j h else 0)

theorem shared_interaction_bound (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (A : Finset E) (e f : E)
    (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) (b : B) (het : net.requester e = some b) :
    |globalConditionalRatio net h A e f-1| * edgeWeight net A f ≤
      sharedInteractionNumerator net h A e f b := by
  have hne : net.source e ≠ b := by intro hs; exact net.noLoop e (by simpa [hs] using het)
  have hloop := net.noLoop f
  have hO := conditionalOO_bounds (blockPinType net.source net.requester A (net.source e)) h h0 h1
  have hC := conditionalOI_bounds (blockPinType net.source net.requester A (net.source e)) h h0 h1
  have hC' := conditionalOI_bounds (blockPinType net.source net.requester A b) h h0 h1
  have hD := conditionalII_bounds (blockPinType net.source net.requester A b) h h0 h1
  have hD1 := conditionalII_le_one (blockPinType net.source net.requester A b) h h0 h1
  have hw := edgeWeight_bounds net A f
  have hwi := edgeWeight_bounds net A e
  have hmulC := mul_nonneg hC.1 (sub_nonneg.mpr hw.2)
  have hmulD := mul_nonneg hD.1 (sub_nonneg.mpr hw.2)
  have hmulDi := mul_nonneg hD.1 (sub_nonneg.mpr hwi.2)
  have hOOII := mul_le_mul_of_nonneg_right
    (oo_ii_absolute_bound _ _ hO.1 hD.1 hD1) (le_of_lt hwi.1)
  have hREV := oi_oi_absolute_identity _ _ hC.1 hC'.1
  rw [globalConditionalRatio_shared_factors net h h0 A e f he hf hef b het]
  by_cases hsI : net.source f = net.source e <;>
    by_cases htI : net.requester f = some (net.source e) <;>
    by_cases hsJ : net.source f = b <;>
    by_cases htJ : net.requester f = some b
  all_goals simp_all [sourcePairFactor, requesterPairFactor, sharedInteractionNumerator,
    edgeWeight, abs_of_nonneg hO.1, abs_of_nonneg hC.1, abs_of_nonneg hC'.1,
    abs_of_nonneg hD.1]
  all_goals
    have hweight : (0 : ℝ) ≤ (optimizedWeight (blockPinType net.source net.requester A (net.source e)) : ℝ) := by
      exact_mod_cast le_of_lt (optimized_weight_bounds _).1
    have hscaled := mul_le_mul_of_nonneg_right hOOII hweight
    nlinarith


def privateInteractionNumerator (net : RedirectionIncidence E B) (h : ℝ)
    (A : Finset E) (e f : E) : ℝ :=
  let i := blockPinType net.source net.requester A (net.source e)
  (if net.source f = net.source e then conditionalOO i h * edgeWeight net A e else 0) +
  (if net.requester f = some (net.source e) then conditionalOI i h else 0)

theorem private_interaction_bound (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (A : Finset E) (e f : E)
    (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) (het : net.requester e = none) :
    |globalConditionalRatio net h A e f-1| * edgeWeight net A f ≤
      privateInteractionNumerator net h A e f := by
  have hloop := net.noLoop f
  have hO := conditionalOO_bounds (blockPinType net.source net.requester A (net.source e)) h h0 h1
  have hC := conditionalOI_bounds (blockPinType net.source net.requester A (net.source e)) h h0 h1
  have hw := edgeWeight_bounds net A f
  have hmulC := mul_nonneg hC.1 (sub_nonneg.mpr hw.2)
  rw [globalConditionalRatio_private net h h0 A e f he hf hef het,
    sourcePairFactor_exact net h h0 A e f he hf hef]
  by_cases hsI : net.source f = net.source e <;>
    by_cases htI : net.requester f = some (net.source e)
  all_goals simp_all [sourcePairFactor, privateInteractionNumerator, edgeWeight,
    abs_of_nonneg hO.1, abs_of_nonneg hC.1]
  all_goals nlinarith

end PoissonReserve.R019
