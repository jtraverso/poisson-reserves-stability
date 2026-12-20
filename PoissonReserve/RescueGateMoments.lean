module

public import PoissonReserve.RescueGateIncidence
public import PoissonReserve.IndependentMoments


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {B E : Type*} [Fintype B] [DecidableEq B]

def gateExpectation (f : (B → Bool) → ℝ) : ℝ :=
  ReadTwo.independentMean (fun _ : B => bernoulliGateWeight) f

theorem gateExpectation_const (c : ℝ) : gateExpectation (fun _ : B → Bool => c) = c :=
  ReadTwo.independentMean_const _ (fun _ => bernoulliGateWeight_sum) c

theorem gateExpectation_add (f g : (B → Bool) → ℝ) :
    gateExpectation (fun z => f z + g z) = gateExpectation f + gateExpectation g :=
  ReadTwo.independentMean_add _ f g

theorem gateExpectation_sub (f g : (B → Bool) → ℝ) :
    gateExpectation (fun z => f z - g z) = gateExpectation f - gateExpectation g :=
  ReadTwo.independentMean_sub _ f g

theorem gateExpectation_const_mul (f : (B → Bool) → ℝ) (c : ℝ) :
    gateExpectation (fun z => c * f z) = c * gateExpectation f :=
  ReadTwo.independentMean_const_mul _ f c

theorem gateExpectation_bit (i : B) : gateExpectation (fun z => gateBit (z i)) = 3/4 := by
  rw [gateExpectation, ReadTwo.independentMean_single _ (fun _ => bernoulliGateWeight_sum)]
  norm_num [ReadTwo.weightedMean, bernoulliGateWeight, gateBit]

theorem gateExpectation_bit_pair (i j : B) (hij : i ≠ j) :
    gateExpectation (fun z => gateBit (z i) * gateBit (z j)) = 9/16 := by
  rw [gateExpectation, ReadTwo.independentMean_pair _ (fun _ => bernoulliGateWeight_sum) i j hij]
  norm_num [ReadTwo.weightedMean, bernoulliGateWeight, gateBit]

theorem gateExpectation_affine (i : B) (K a : ℝ) :
    gateExpectation (fun z => K + a * gateBit (z i)) = K + 3*a/4 := by
  rw [gateExpectation_add, gateExpectation_const, gateExpectation_const_mul, gateExpectation_bit]
  ring

theorem gateExpectation_affine_square (i : B) (K a : ℝ) :
    gateExpectation (fun z => (K + a * gateBit (z i)) ^ 2) =
      (K + 3*a/4) ^ 2 + 3*a^2/16 := by
  have heq : (fun z : B → Bool => (K + a * gateBit (z i)) ^ 2) =
      (fun z => K^2 + (a^2 + 2*K*a) * gateBit (z i)) := by
    funext z
    cases z i
    · simp [gateBit]
    · simp only [gateBit, ite_true, mul_one]
      ring
  rw [heq, gateExpectation_affine]
  ring

theorem gateExpectation_two_affine (i j : B) (K a c : ℝ) :
    gateExpectation (fun z => K + a * gateBit (z i) + c * (1 - gateBit (z j))) =
      K + 3*a/4 + c/4 := by
  have heq : (fun z : B → Bool => K + a * gateBit (z i) + c * (1 - gateBit (z j))) =
      (fun z => K + c + a * gateBit (z i) - c * gateBit (z j)) := by funext z; ring
  rw [heq, gateExpectation_sub, gateExpectation_affine, gateExpectation_const_mul, gateExpectation_bit]
  ring

theorem gateExpectation_two_affine_square (i j : B) (hij : i ≠ j) (K a c : ℝ) :
    gateExpectation (fun z => (K + a * gateBit (z i) + c * (1 - gateBit (z j))) ^ 2) =
      (K + 3*a/4 + c/4) ^ 2 + 3*(a^2+c^2)/16 := by
  have heq : (fun z : B → Bool => (K + a * gateBit (z i) + c * (1 - gateBit (z j))) ^ 2) =
      (fun z => (K+c)^2 + (a^2 + 2*a*(K+c))*gateBit (z i) +
        (c^2 - 2*c*(K+c))*gateBit (z j) - (2*a*c)*(gateBit (z i)*gateBit (z j))) := by
    funext z
    cases z i <;> cases z j <;> simp [gateBit] <;> ring
  rw [heq, gateExpectation_sub, gateExpectation_add, gateExpectation_affine,
    gateExpectation_const_mul, gateExpectation_const_mul, gateExpectation_bit,
    gateExpectation_bit_pair i j hij]
  ring

def rescueGateMean (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r : ℝ) (e : E) : ℝ :=
  q + 3*a/4 + match net.requester e with
    | none => q*r
    | some b => if omittedRow (u b) = net.slot b e then q else c/4

def rescueGateVariance (net : RedirectionIncidence E B) (u : B → InjectionState)
    (a c : ℝ) (e : E) : ℝ :=
  3*a^2/16 + match net.requester e with
    | none => 0
    | some b => if omittedRow (u b) = net.slot b e then 0 else 3*c^2/16

theorem rescueGateFactor_mean (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r : ℝ) (e : E) :
    gateExpectation (rescueGateFactor net u q a c r e) = rescueGateMean net u q a c r e := by
  change gateExpectation (fun z => rescueGateFactor net u q a c r e z) = _
  cases he : net.requester e with
  | none =>
      have hfun : rescueGateFactor net u q a c r e =
          (fun z => (q + q*r) + a*gateBit (z (net.source e))) := by
        funext z
        simp only [rescueGateFactor, he]
        ring
      rw [hfun, gateExpectation_affine]
      simp only [rescueGateMean, he]
      ring
  | some b =>
      by_cases ho : omittedRow (u b) = net.slot b e
      · have hfun : rescueGateFactor net u q a c r e =
            (fun z => (q+q) + a*gateBit (z (net.source e))) := by
          funext z
          simp only [rescueGateFactor, he, ho, ite_true]
          ring
        rw [hfun, gateExpectation_affine]
        simp only [rescueGateMean, he, ho, ite_true]
        ring
      · simpa only [rescueGateFactor, rescueGateMean, he, ite_eq_right ho] using
          gateExpectation_two_affine (net.source e) b q a c

theorem rescueGateFactor_second_moment (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r : ℝ) (e : E) :
    gateExpectation (fun z => rescueGateFactor net u q a c r e z ^ 2) =
      rescueGateMean net u q a c r e ^ 2 + rescueGateVariance net u a c e := by
  cases he : net.requester e with
  | none =>
      have hfun : (fun z => rescueGateFactor net u q a c r e z ^ 2) =
          (fun z => ((q + q*r) + a*gateBit (z (net.source e))) ^ 2) := by
        funext z
        simp only [rescueGateFactor, he]
        ring
      rw [hfun, gateExpectation_affine_square]
      simp only [rescueGateMean, rescueGateVariance, he]
      ring
  | some b =>
      by_cases ho : omittedRow (u b) = net.slot b e
      · have hfun : (fun z => rescueGateFactor net u q a c r e z ^ 2) =
            (fun z => ((q+q) + a*gateBit (z (net.source e))) ^ 2) := by
          funext z
          simp only [rescueGateFactor, he, ho, ite_true]
          ring
        rw [hfun, gateExpectation_affine_square]
        simp only [rescueGateMean, rescueGateVariance, he, ho, ite_true]
        ring
      · have hne : net.source e ≠ b := by
          intro hs
          exact net.noLoop e (by simpa [hs] using he)
        have h := gateExpectation_two_affine_square (net.source e) b hne q a c
        simpa only [rescueGateFactor, rescueGateMean, rescueGateVariance, he,
          ite_eq_right ho, add_div, mul_add] using h

omit [Fintype B] [DecidableEq B] in
theorem rescueGateVariance_bound (net : RedirectionIncidence E B) (u : B → InjectionState)
    (a c : ℝ) (e : E) : rescueGateVariance net u a c e ≤ 3*(a^2+c^2)/16 := by
  unfold rescueGateVariance
  split
  · nlinarith [sq_nonneg c]
  · split_ifs
    · nlinarith [sq_nonneg c]
    · apply le_of_eq
      ring

end PoissonReserve.R019
