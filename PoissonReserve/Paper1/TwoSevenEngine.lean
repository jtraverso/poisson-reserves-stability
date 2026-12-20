module

public import PoissonReserve.RepairGateComparison
public import PoissonReserve.PhysicalRestriction

/-!
# Exact evaluation engine for the gate averages of `(s, d) = (2, 7)`

`rescueGateAverage` and `repairGateAverage` are finite sums over six injections per block and
Bernoulli gates.  For a fixed gate vector, the summand factors over blocks: block `b` sees its
outgoing edges through the injection indicator and its incoming (shared) edges through the
omitted row.  This turns each average into an explicit polynomial once the incidence type of
the support is known.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

section Engine
variable {X B : Type*} [Fintype X] [Fintype B] [DecidableEq X] [DecidableEq B]

/-- Indicator that injection state `x` sends column `c` to slot `s`. -/
def injInd (x : InjectionState) (c : Fin 2) (s : Fin 3) : ℝ :=
  if injectionRow x c = s then 1 else 0

/-- Selection by the omitted row of injection state `x`. -/
def omitSel (x : InjectionState) (s : Fin 3) (Y M : ℝ) : ℝ :=
  if omittedRow x = s then Y else M

/-- The local factor of block `b` at injection state `x`: outgoing indicators, then incoming
factors. -/
def tsBlock (N : RedirectionIncidence X B) (G : X → InjectionState → (B → Bool) → ℝ)
    (b : B) (z : B → Bool) (x : InjectionState) : ℝ :=
  (∏ e, if N.source e = b then injInd x (N.column e) (N.slot b e) else 1) *
    ∏ e, if N.requester e = some b then G e x z else 1

/-- The private factors, which do not read any injection. -/
def tsPriv (N : RedirectionIncidence X B) (G : X → InjectionState → (B → Bool) → ℝ)
    (z : B → Bool) : ℝ :=
  ∏ e, if N.requester e = none then G e 0 z else 1

omit [Fintype X] [DecidableEq X] in
theorem ts_source_part (N : RedirectionIncidence X B) (u : B → InjectionState) (e : X) :
    (∏ b, (if N.source e = b then injInd (u b) (N.column e) (N.slot b e) else 1)) =
      injInd (u (N.source e)) (N.column e) (N.slot (N.source e) e) := by
  rw [Finset.prod_ite_eq]
  simp

omit [Fintype X] [DecidableEq X] in
theorem ts_requester_part (N : RedirectionIncidence X B) (G : X → InjectionState → (B → Bool) → ℝ)
    (u : B → InjectionState) (z : B → Bool) (e : X) :
    (∏ b, (if N.requester e = some b then G e (u b) z else 1)) =
      match N.requester e with
      | none => 1
      | some b => G e (u b) z := by
  cases h : N.requester e with
  | none => simp
  | some b' =>
      simp only [Option.some.injEq]
      rw [Finset.prod_ite_eq]
      simp

theorem ts_pointwise (N : RedirectionIncidence X B) (G : X → InjectionState → (B → Bool) → ℝ)
    (F : (B → InjectionState) → X → (B → Bool) → ℝ)
    (hF : ∀ u e z, F u e z = match N.requester e with
      | none => G e 0 z
      | some b => G e (u b) z)
    (u : B → InjectionState) (z : B → Bool) [Decidable (realizesSupport N u)] :
    (if realizesSupport N u then ∏ e, F u e z else 0) =
      tsPriv N G z * ∏ b, tsBlock N G b z (u b) := by
  unfold tsPriv tsBlock
  rw [Finset.prod_mul_distrib, Finset.prod_comm,
    Finset.prod_comm (f := fun b e => if N.requester e = some b then G e (u b) z else 1)]
  simp_rw [ts_source_part N u, ts_requester_part N G u z]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hpt : ∀ e, ((if N.requester e = none then G e 0 z else 1) *
      (injInd (u (N.source e)) (N.column e) (N.slot (N.source e) e) *
        (match N.requester e with
          | none => 1
          | some b => G e (u b) z))) =
      injInd (u (N.source e)) (N.column e) (N.slot (N.source e) e) * F u e z := by
    intro e
    rw [hF u e z]
    cases N.requester e <;> simp [mul_comm]
  simp_rw [hpt]
  rw [Finset.prod_mul_distrib]
  unfold injInd
  rw [Finset.prod_boole]
  by_cases hr : realizesSupport N u
  · have hr' : ∀ e ∈ (Finset.univ : Finset X),
        injectionRow (u (N.source e)) (N.column e) = N.slot (N.source e) e := fun e _ => hr e
    rw [if_pos hr, if_pos hr', one_mul]
  · have hr' : ¬ ∀ e ∈ (Finset.univ : Finset X),
        injectionRow (u (N.source e)) (N.column e) = N.slot (N.source e) e :=
      fun h => hr (fun e => h e (Finset.mem_univ e))
    rw [if_neg hr, if_neg hr', zero_mul]

/-- Block factorization of any gate average whose edge factors read the injection only at the
requesting block. -/
theorem ts_average (N : RedirectionIncidence X B) (G : X → InjectionState → (B → Bool) → ℝ)
    (F : (B → InjectionState) → X → (B → Bool) → ℝ)
    (hF : ∀ u e z, F u e z = match N.requester e with
      | none => G e 0 z
      | some b => G e (u b) z)
    [∀ u, Decidable (realizesSupport N u)] :
    (∑ u : B → InjectionState, injectionProductWeight u *
      (if realizesSupport N u then (1/2 : ℝ)^Fintype.card X *
        gateExpectation (fun z => ∏ e, F u e z) else 0)) =
      (1/2 : ℝ)^Fintype.card X * gateExpectation (fun z =>
        tsPriv N G z * ∏ b, ((1/6 : ℝ) * ∑ x, tsBlock N G b z x)) := by
  have hterm : ∀ u : B → InjectionState, injectionProductWeight u *
      (if realizesSupport N u then (1/2 : ℝ)^Fintype.card X *
        gateExpectation (fun z => ∏ e, F u e z) else 0) =
      (1/2 : ℝ)^Fintype.card X * gateExpectation (fun z =>
        tsPriv N G z * ∏ b, ((1/6 : ℝ) * tsBlock N G b z (u b))) := by
    intro u
    have hz : ∀ z, tsPriv N G z * ∏ b, ((1/6 : ℝ) * tsBlock N G b z (u b)) =
        injectionProductWeight u * (if realizesSupport N u then ∏ e, F u e z else 0) := by
      intro z
      rw [ts_pointwise N G F hF u z, Finset.prod_mul_distrib]
      unfold injectionProductWeight
      ring
    simp_rw [hz]
    rw [gateExpectation_const_mul]
    by_cases hr : realizesSupport N u
    · simp only [if_pos hr]
      ring
    · simp only [if_neg hr, mul_zero]
      rw [gateExpectation_const]
      ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  unfold gateExpectation ReadTwo.independentMean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  simp_rw [Finset.mul_sum]
  exact (Fintype.prod_sum (fun b x => (1/6 : ℝ) * tsBlock N G b z x)).symm

/-- The rescue edge function read at the requesting block. -/
def rescueG (N : RedirectionIncidence X B) (q a c r : ℝ) (e : X) (x : InjectionState)
    (z : B → Bool) : ℝ :=
  q + a * gateBit (z (N.source e)) +
    match N.requester e with
    | none => q * r
    | some b => omitSel x (N.slot b e) q (c * (1 - gateBit (z b)))

/-- The repair edge function read at the requesting block. -/
def repairG (N : RedirectionIncidence X B) (q a h : ℝ) (e : X) (x : InjectionState)
    (z : B → Bool) : ℝ :=
  q + a * gateBit (z (N.source e)) +
    match N.requester e with
    | none => h * q * (1/3)
    | some b => omitSel x (N.slot b e) (h * q) 0

theorem rescueGateAverage_factor (N : RedirectionIncidence X B) (q a c r : ℝ) :
    rescueGateAverage N q a c r = (1/2 : ℝ)^Fintype.card X * gateExpectation (fun z =>
      tsPriv N (rescueG N q a c r) z *
        ∏ b, ((1/6 : ℝ) * ∑ x, tsBlock N (rescueG N q a c r) b z x)) := by
  classical
  unfold rescueGateAverage
  convert ts_average N (rescueG N q a c r) (fun u e z => rescueGateFactor N u q a c r e z) _
  intro u e z
  cases h : N.requester e <;> simp [rescueGateFactor, rescueG, omitSel, h]

theorem repairGateAverage_factor (N : RedirectionIncidence X B) (q a h : ℝ) :
    repairGateAverage N q a h = (1/2 : ℝ)^Fintype.card X * gateExpectation (fun z =>
      tsPriv N (repairG N q a h) z *
        ∏ b, ((1/6 : ℝ) * ∑ x, tsBlock N (repairG N q a h) b z x)) := by
  classical
  unfold repairGateAverage
  convert ts_average N (repairG N q a h) (fun u e z => repairGateFactor N u q a h e z) _
  intro u e z
  cases hr : N.requester e <;>
    simp [repairGateFactor, repairG, repairRowAmplitude, omitSel, hr]

end Engine

section TwoGates
variable {B : Type*} [Fintype B] [DecidableEq B]

def twoGate (b₀ : B) (β₀ β₁ : Bool) : B → Bool := fun b => if b = b₀ then β₀ else β₁

theorem gateExpectation_twoBlock (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (f : (B → Bool) → ℝ) :
    gateExpectation f = ∑ β₀ : Bool, ∑ β₁ : Bool,
      bernoulliGateWeight β₀ * bernoulliGateWeight β₁ * f (twoGate b₀ β₀ β₁) := by
  have hmem : ∀ b : B, b = b₀ ∨ b = b₁ := by
    intro b
    have hb : b ∈ (Finset.univ : Finset B) := Finset.mem_univ b
    rw [hB] at hb
    simpa using hb
  let e : (B → Bool) ≃ Bool × Bool :=
    { toFun := fun z => (z b₀, z b₁)
      invFun := fun p => twoGate b₀ p.1 p.2
      left_inv := by
        intro z
        funext b
        unfold twoGate
        rcases hmem b with rfl | rfl
        · simp
        · simp [Ne.symm hne]
      right_inv := by
        intro p
        simp [twoGate, Ne.symm hne] }
  unfold gateExpectation ReadTwo.independentMean
  rw [← Fintype.sum_prod_type']
  rw [← e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  have hp : (∏ b, bernoulliGateWeight (twoGate b₀ p.1 p.2 b)) =
      bernoulliGateWeight p.1 * bernoulliGateWeight p.2 := by
    rw [hB, Finset.prod_pair hne]
    simp [twoGate, Ne.symm hne]
  change (∏ b, bernoulliGateWeight (twoGate b₀ p.1 p.2 b)) * f (twoGate b₀ p.1 p.2) = _
  rw [hp]

omit [Fintype B] in
@[simp] theorem twoGate_left (b₀ : B) (β₀ β₁ : Bool) : twoGate b₀ β₀ β₁ b₀ = β₀ := by
  simp [twoGate]

omit [Fintype B] in
theorem twoGate_right (b₀ b₁ : B) (hne : b₀ ≠ b₁) (β₀ β₁ : Bool) :
    twoGate b₀ β₀ β₁ b₁ = β₁ := by
  simp [twoGate, Ne.symm hne]

end TwoGates

end PoissonReserve.Paper1
