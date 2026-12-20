module

public import PoissonReserve.RedirectionNetwork
public import PoissonReserve.ReadTwoArbitrary


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def injectionColumn (u : InjectionState) (r : Fin 3) : Fin 2 :=
  if injectionRow u 0 = r then 0 else 1

theorem injectionColumn_row : ∀ (u : InjectionState) (r : Fin 3),
    omittedRow u ≠ r → injectionRow u (injectionColumn u r) = r := by
  decide +kernel

theorem injectionColumn_injection : ∀ (u : InjectionState) (c : Fin 2),
    injectionColumn u (injectionRow u c) = c := by
  decide +kernel

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

def realizesSupport (net : RedirectionIncidence E B) (u : B → InjectionState) : Prop :=
  ∀ e, injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e

def gateReadsEdge (net : RedirectionIncidence E B) (u : B → InjectionState) (b : B) (e : E) : Prop :=
  net.source e = b ∨ (net.requester e = some b ∧ omittedRow (u b) ≠ net.slot b e)

instance (net : RedirectionIncidence E B) (u : B → InjectionState) (b : B) (e : E) :
    Decidable (gateReadsEdge net u b e) := by
  unfold gateReadsEdge
  infer_instance

def gateDependencies (net : RedirectionIncidence E B) (u : B → InjectionState) (e : E) : Finset B :=
  Finset.univ.filter (fun b => gateReadsEdge net u b e)

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem gateReadsEdge_incident (net : RedirectionIncidence E B) (u : B → InjectionState)
    (b : B) (e : E) (h : gateReadsEdge net u b e) :
    net.source e = b ∨ net.requester e = some b :=
  h.imp_right And.left

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem gateReadsEdge_used (net : RedirectionIncidence E B) (u : B → InjectionState)
    (hu : realizesSupport net u) (b : B) (e : E) (h : gateReadsEdge net u b e) :
    omittedRow (u b) ≠ net.slot b e := by
  rcases h with hs | ht
  · subst b
    rw [← hu e]
    exact Ne.symm (omitted_not_in_image (u (net.source e)) (net.column e))
  · exact ht.2

omit [DecidableEq E] in
/-- Every occurrence of a gate is carried by a different one of its two injection columns. -/
theorem rescue_gate_read_two (net : RedirectionIncidence E B) (u : B → InjectionState)
    (hu : realizesSupport net u) (b : B) :
    (Finset.univ.filter (fun e => b ∈ gateDependencies net u e)).card ≤ 2 := by
  have hcap : (Finset.univ.filter (fun e => b ∈ gateDependencies net u e)).card ≤
      (Finset.univ : Finset (Fin 2)).card := by
    apply Finset.card_le_card_of_injOn (fun e => injectionColumn (u b) (net.slot b e))
    · intro e _
      exact Finset.mem_univ _
    · intro e he f hf hef
      have he' := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
      have hf' := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).2).2
      apply net.rowInjective b e f (gateReadsEdge_incident net u b e he')
        (gateReadsEdge_incident net u b f hf')
      have hes := injectionColumn_row (u b) (net.slot b e) (gateReadsEdge_used net u hu b e he')
      have hfs := injectionColumn_row (u b) (net.slot b f) (gateReadsEdge_used net u hu b f hf')
      exact hes.symm.trans ((congrArg (injectionRow (u b)) hef).trans hfs)
  simpa using hcap

def gateBit (b : Bool) : ℝ := if b then 1 else 0

def bernoulliGateWeight (b : Bool) : ℝ := if b then 3/4 else 1/4

theorem gateBit_bounds (b : Bool) : 0 ≤ gateBit b ∧ gateBit b ≤ 1 := by
  cases b <;> norm_num [gateBit]

theorem bernoulliGateWeight_nonneg (b : Bool) : 0 ≤ bernoulliGateWeight b := by
  cases b <;> norm_num [bernoulliGateWeight]

theorem bernoulliGateWeight_sum : ∑ b, bernoulliGateWeight b = 1 := by
  norm_num [bernoulliGateWeight]

def rescueGateFactor (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r : ℝ) (e : E) (z : B → Bool) : ℝ :=
  q + a * gateBit (z (net.source e)) +
    match net.requester e with
    | none => q * r
    | some b => if omittedRow (u b) = net.slot b e then q else c * (1 - gateBit (z b))

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem rescueGateFactor_nonneg (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (e : E) (z : B → Bool) : 0 ≤ rescueGateFactor net u q a c r e z := by
  have hbit := gateBit_bounds (z (net.source e))
  have hbase := add_nonneg hq (mul_nonneg ha hbit.1)
  unfold rescueGateFactor
  split
  · exact add_nonneg hbase (mul_nonneg hq hr)
  · rename_i b _
    split_ifs
    · exact add_nonneg hbase hq
    · have hb := gateBit_bounds (z b)
      exact add_nonneg (add_nonneg hq (mul_nonneg ha hbit.1)) (mul_nonneg hc (by linarith))

omit [Fintype E] [DecidableEq E] in
theorem rescueGateFactor_reads (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r : ℝ) (e : E) :
    ReadTwo.Reads (gateDependencies net u e) (rescueGateFactor net u q a c r e) := by
  intro x y hxy
  have hs : x (net.source e) = y (net.source e) := hxy _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
  unfold rescueGateFactor
  rw [hs]
  split
  · rfl
  · rename_i b hb
    split_ifs with ho
    · rfl
    · have ht : x b = y b := hxy b
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hb, ho⟩⟩)
      rw [ht]

/-- The graph Cauchy–Schwarz comparison for the actual row factors of the rescue. -/
theorem rescue_gate_finner (net : RedirectionIncidence E B) (u : B → InjectionState)
    (hu : realizesSupport net u) (q a c r : ℝ)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ReadTwo.independentMean (fun _ : B => bernoulliGateWeight)
      (fun z => ∏ e, rescueGateFactor net u q a c r e z) ≤
      ∏ e, Real.sqrt (ReadTwo.independentMean (fun _ : B => bernoulliGateWeight)
        (fun z => rescueGateFactor net u q a c r e z ^ 2)) := by
  apply ReadTwo.read_two_finner_arbitrary _ _ (gateDependencies net u)
  · exact fun _ => bernoulliGateWeight_nonneg
  · exact fun _ => bernoulliGateWeight_sum
  · exact rescueGateFactor_nonneg net u q a c r hq ha hc hr
  · exact rescueGateFactor_reads net u q a c r
  · exact rescue_gate_read_two net u hu

end PoissonReserve.R019
