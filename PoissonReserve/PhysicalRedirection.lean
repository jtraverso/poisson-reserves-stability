module

public import PoissonReserve.RedirectionCurvature


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

/-- Physical incidences before choosing a compatible set of edges. Rows may be
shared by two blocks, columns are private, and each block has three row slots.
The Boolean label orients the two possible requests at a shared physical row. -/
structure PhysicalIncidence (E B R : Type*) where
  source : E → B
  requester : E → Option B
  column : E → Fin 2
  slot : B → E → Fin 3
  row : E → R
  label : E → Bool
  rowShared : R → Bool
  noLoop : ∀ e, requester e ≠ some (source e)
  requesterShared : ∀ e, (requester e).isSome = rowShared (row e)
  labelSameSource : ∀ e f, row e = row f → source e = source f → label e = label f
  labelDistinctSource : ∀ e f, row e = row f → source e ≠ source f → label e ≠ label f
  otherRequester : ∀ e f, row e = row f → source e ≠ source f → requester e = some (source f)
  requesterSameSource : ∀ e f, row e = row f → source e = source f → requester e = requester f
  rowSlot : ∀ b e f, (source e = b ∨ requester e = some b) →
    (source f = b ∨ requester f = some b) → (slot b e = slot b f ↔ row e = row f)
  edge_ext : ∀ e f, source e = source f → column e = column f → row e = row f → e = f

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

def physicalCompatible (net : PhysicalIncidence E B R) (e f : E) : Prop :=
  net.row e ≠ net.row f ∧ (net.source e ≠ net.source f ∨ net.column e ≠ net.column f)

open scoped PoissonReserve.WeightNumerals in
def physicalRowRate (net : PhysicalIncidence E B R) (h : ℝ) (r : R) : ℝ :=
  if net.rowShared r then h else h/3

def orientChoice (label : Bool) (z : Bool × Bool) : Bool × Bool :=
  (decide (z.1 = label), z.2)

def physicalOmittedAt (net : PhysicalIncidence E B R) (u : B → InjectionState) (e : E) : Bool :=
  match net.requester e with
  | none => true
  | some b => decide (omittedRow (u b) = net.slot b e)

def physicalEdgeSelected (net : PhysicalIncidence E B R) (u : B → InjectionState)
    (e : E) (z : Bool × Bool) : Prop :=
  injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e ∧
    rowSelected (physicalOmittedAt net u e) (orientChoice (net.label e) z)

instance (net : PhysicalIncidence E B R) (u : B → InjectionState)
    (e : E) (z : Bool × Bool) : Decidable (physicalEdgeSelected net u e z) :=
  inferInstanceAs (Decidable (
    injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e ∧
    rowSelected (physicalOmittedAt net u e) (orientChoice (net.label e) z)))

abbrev PhysicalSample (B R : Type*) := (B → InjectionState) × (R → Bool × Bool)

def physicalWeight (net : PhysicalIncidence E B R) (h : ℝ) (ω : PhysicalSample B R) : ℝ :=
  injectionProductWeight ω.1 * productChoiceWeight (fun r => rowChoiceWeight (physicalRowRate net h r)) ω.2

def physicalOutput (net : PhysicalIncidence E B R) (ω : PhysicalSample B R) : Finset E :=
  Finset.univ.filter (fun e => physicalEdgeSelected net ω.1 e (ω.2 (net.row e)))

def physicalInclusion (net : PhysicalIncidence E B R) (h : ℝ) (A : Finset E) : ℝ :=
  inclusionMass (physicalWeight net h) (physicalOutput net) A

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem physicalRowRate_bounds (net : PhysicalIncidence E B R) (h : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (r : R) : 0 ≤ physicalRowRate net h r ∧ physicalRowRate net h r ≤ 1 := by
  unfold physicalRowRate
  split_ifs <;> constructor <;> linarith

omit [Fintype E] [DecidableEq E] in
theorem physicalWeight_probability (net : PhysicalIncidence E B R) (h : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) : probabilityWeights (physicalWeight net h) := by
  have hr : ∀ r, probabilityWeights (rowChoiceWeight (physicalRowRate net h r)) := by
    intro r
    exact rowChoiceWeight_probability _ (physicalRowRate_bounds net h h0 h1 r).1
      (physicalRowRate_bounds net h h0 h1 r).2
  have hp := productChoiceWeight_probability _ hr
  constructor
  · intro ω
    exact mul_nonneg (injectionProductWeight_probability.1 _) (hp.1 _)
  · unfold physicalWeight
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hp.2, mul_one]
    exact injectionProductWeight_probability.2

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem orientChoice_involution (label : Bool) (z : Bool × Bool) :
    orientChoice label (orientChoice label z) = z := by
  rcases z with ⟨a,b⟩
  cases label <;> cases a <;> rfl

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem orientChoice_weight (label : Bool) (rate : ℝ) (z : Bool × Bool) :
    rowChoiceWeight rate (orientChoice label z) = rowChoiceWeight rate z := by rfl

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem rowSelected_oriented_false (label : Bool) (z : Bool × Bool) :
    rowSelected false (orientChoice label z) ↔ z.1 = label := by
  rcases z with ⟨a,b⟩
  cases label <;> cases a <;> cases b <;> decide

omit [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem physical_selected_compatible (net : PhysicalIncidence E B R)
    (ω : PhysicalSample B R) (e f : E) (he : e ∈ physicalOutput net ω)
    (hf : f ∈ physicalOutput net ω) (hef : e ≠ f) : physicalCompatible net e f := by
  have he' := (Finset.mem_filter.mp he).2
  have hf' := (Finset.mem_filter.mp hf).2
  have hcol : net.source e = net.source f → net.column e = net.column f → False := by
    intro hs hc
    have hslot : net.slot (net.source e) e = net.slot (net.source e) f := by
      exact he'.1.symm.trans (by simpa [hs, hc] using hf'.1)
    have hr := (net.rowSlot (net.source e) e f (Or.inl rfl) (Or.inl hs.symm)).mp hslot
    exact hef (net.edge_ext e f hs hc hr)
  have hrow : net.row e ≠ net.row f := by
    intro hr
    by_cases hs : net.source e = net.source f
    · have hslot := (net.rowSlot (net.source e) e f (Or.inl rfl) (Or.inl hs.symm)).mpr hr
      have hc : net.column e = net.column f := injection_injective (ω.1 (net.source e)) (by
        exact he'.1.trans (hslot.trans (by simpa [hs] using hf'.1.symm)))
      exact hcol hs hc
    · have hte := net.otherRequester e f hr hs
      have htf := net.otherRequester f e hr.symm (Ne.symm hs)
      have hoe : physicalOmittedAt net ω.1 e = false := by
        have hslot := (net.rowSlot (net.source f) e f (Or.inr hte) (Or.inl rfl)).mpr hr
        have hne := omitted_not_in_image (ω.1 (net.source f)) (net.column f)
        simp only [physicalOmittedAt, hte]
        apply decide_eq_false
        rw [hslot, ← hf'.1]
        exact Ne.symm hne
      have hof : physicalOmittedAt net ω.1 f = false := by
        have hslot := (net.rowSlot (net.source e) f e (Or.inr htf) (Or.inl rfl)).mpr hr.symm
        have hne := omitted_not_in_image (ω.1 (net.source e)) (net.column e)
        simp only [physicalOmittedAt, htf]
        apply decide_eq_false
        rw [hslot, ← he'.1]
        exact Ne.symm hne
      have hle := he'.2
      have hlf := hf'.2
      rw [hoe, rowSelected_oriented_false] at hle
      rw [hof, rowSelected_oriented_false] at hlf
      exact net.labelDistinctSource e f hr hs (hle.symm.trans (by simpa [hr] using hlf))
  refine ⟨hrow, ?_⟩
  by_cases hs : net.source e = net.source f
  · exact Or.inr (fun hc => hcol hs hc)
  · exact Or.inl hs

omit [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem physical_lawCompatible (net : PhysicalIncidence E B R) (h : ℝ) :
    lawCompatible (physicalCompatible net) (physicalWeight net h) (physicalOutput net) := by
  intro ω _ e he f hf hef
  exact physical_selected_compatible net ω e f he hf hef

end PoissonReserve.R019
