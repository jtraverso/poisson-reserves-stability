module

public import PoissonReserve.RescueGateMoments


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

def categoryIndicator (a b : Bool) : ℝ := if a = b then 1 else 0

def categoryExpectation (F : (R → Bool) → ℝ) : ℝ :=
  ReadTwo.independentMean (fun _ : R => fun _ : Bool => (1/2 : ℝ)) F

theorem categoryExpectation_const (a : ℝ) : categoryExpectation (fun _ : R → Bool => a) = a := by
  exact ReadTwo.independentMean_const _ (by intro r; norm_num) a

theorem categoryExpectation_add (F G : (R → Bool) → ℝ) :
    categoryExpectation (fun z => F z + G z) = categoryExpectation F + categoryExpectation G :=
  ReadTwo.independentMean_add _ F G

theorem categoryExpectation_sub (F G : (R → Bool) → ℝ) :
    categoryExpectation (fun z => F z - G z) = categoryExpectation F - categoryExpectation G :=
  ReadTwo.independentMean_sub _ F G

theorem categoryExpectation_const_mul (F : (R → Bool) → ℝ) (a : ℝ) :
    categoryExpectation (fun z => a * F z) = a * categoryExpectation F :=
  ReadTwo.independentMean_const_mul _ F a

theorem categoryExpectation_indicator (r : R) (label : Bool) :
    categoryExpectation (fun z => categoryIndicator (z r) label) = 1/2 := by
  rw [categoryExpectation, ReadTwo.independentMean_single _ (by intro r; norm_num) r
    (fun x => categoryIndicator x label)]
  cases label <;> norm_num [ReadTwo.weightedMean, categoryIndicator]

theorem categoryExpectation_indicator_pair (r s : R) (hrs : r ≠ s) (a b : Bool) :
    categoryExpectation (fun z => categoryIndicator (z r) a * categoryIndicator (z s) b) = 1/4 := by
  rw [categoryExpectation, ReadTwo.independentMean_pair _ (by intro r; norm_num) r s hrs
    (fun x => categoryIndicator x a) (fun x => categoryIndicator x b)]
  cases a <;> cases b <;> norm_num [ReadTwo.weightedMean, categoryIndicator]

theorem categoryExpectation_if (r : R) (label : Bool) (a b : ℝ) :
    categoryExpectation (fun z => if z r = label then a else b) = (a+b)/2 := by
  rw [categoryExpectation, ReadTwo.independentMean_single _ (by intro r; norm_num) r
    (fun x : Bool => if x = label then a else b)]
  cases label <;> simp [ReadTwo.weightedMean] <;> ring

theorem categoryExpectation_conditional (r s : R) (hrs : r ≠ s) (a b : Bool) (A B C : ℝ) :
    categoryExpectation (fun z => if z r = a then A else B-C*categoryIndicator (z s) b) =
      A/2+B/2-C/4 := by
  have heq : (fun z : R → Bool => if z r = a then A else B-C*categoryIndicator (z s) b) =
      (fun z => B+(A-B)*categoryIndicator (z r) a-C*categoryIndicator (z s) b+
        C*(categoryIndicator (z r) a*categoryIndicator (z s) b)) := by
    funext z
    by_cases hz : z r = a <;> simp [hz, categoryIndicator]
  rw [heq, categoryExpectation_add, categoryExpectation_sub, categoryExpectation_add,
    categoryExpectation_const, categoryExpectation_const_mul, categoryExpectation_const_mul,
    categoryExpectation_const_mul, categoryExpectation_indicator, categoryExpectation_indicator,
    categoryExpectation_indicator_pair r s hrs a b]
  ring

theorem gateExpectation_if (i : B) (a b : ℝ) :
    gateExpectation (fun z => if z i then a else b) = 3*a/4+b/4 := by
  rw [gateExpectation, ReadTwo.independentMean_single _ (fun _ => bernoulliGateWeight_sum) i
    (fun x : Bool => if x then a else b)]
  simp [ReadTwo.weightedMean, bernoulliGateWeight]
  ring

end PoissonReserve.R019
