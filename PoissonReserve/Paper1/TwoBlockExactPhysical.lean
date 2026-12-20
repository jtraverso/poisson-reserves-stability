module

public import PoissonReserve.Paper1.TwoBlockExactBank
public import PoissonReserve.PhysicalRequirementBank

@[expose] public section

/-!
# The exact marked bank identity for the actual marked sampler

Instantiates `marked_bank_exact` with the owned-column data of an auxiliary `θ`, the trigger
and ordinary requirements of a compatible canonical set `S`, and their requirement keys.
-/

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

set_option linter.unusedSectionVars false

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

theorem rescueRequirement_trigger_initial :
    ∀ (shared : Bool) (available opened : Bool → Bool) (chosen target : Bool),
      rescueRequirement shared available opened chosen target = .trigger →
      initialRowEdge available opened chosen = none := by
  decide +kernel

theorem physical_trigger_row_not_owned (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (e : E)
    (ht : physicalRescueRequirement net θ e = .trigger)
    (j : B) (t : Bool) (hj : t ∈ markedOccupied net θ j) :
    net.row (canonicalEdge net θ.1 j t) ≠ net.row e := by
  have hi := rescueRequirement_trigger_initial (net.rowShared (net.row e))
    (markedRowAvailable net θ.1 (net.row e)) (markedRowOpened net θ (net.row e))
    (θ.2.2 (net.row e)) (net.label e) ht
  have hp := (markedInitial_at net θ (j,t)).2 hj
  intro hr
  simp only [canonicalRequestKey, hr] at hp
  rw [hi] at hp
  cases hp

theorem physical_owned_rows_distinct (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (i j : B) (t s : Bool)
    (ht : t ∈ markedOccupied net θ i) (hs : s ∈ markedOccupied net θ j)
    (hr : net.row (canonicalEdge net θ.1 i t) = net.row (canonicalEdge net θ.1 j s)) : i = j := by
  have ht' := (Finset.mem_filter.mp ht).2
  have hs' := (Finset.mem_filter.mp hs).2
  have hl : net.label (canonicalEdge net θ.1 i t) = net.label (canonicalEdge net θ.1 j s) := by
    rw [← ht'.2, ← hs'.2, hr]
  by_contra hij
  have hsi := (canonicalEdge_spec net θ.1 i t).1
  have hsj := (canonicalEdge_spec net θ.1 j s).1
  exact net.labelDistinctSource _ _ hr (by rw [hsi, hsj]; exact hij) hl

/-- The occupied ordinary requirements of `S` under `θ`. -/
def physicalOccOrd (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (S : Finset E) : Finset S :=
  (physicalOrdinarySet net θ S).filter
    (fun e => markedOccupied net θ (physicalRequirementKey net θ e.val).1 ≠ ∅)

/-- **Exact marked bank mass** of the requirement event of a compatible canonical set. -/
theorem physicalRequirement_exact_mass [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (hu : ∀ e ∈ S, physicalCanonical net θ.1 e) :
    markedBankEventMass (markedOwnedColumnData net emb θ) Finset.univ
      (physicalRequirementEvent net emb θ S hS hu) =
      ∑ U ∈ (physicalOccOrd net θ S).powerset, (-1 : ℝ) ^ U.card *
        (bankQ ((Fintype.card V : ℝ) - 1) ((physicalTriggerSet net θ S).card + 2 * U.card) *
          bankAvoidance ((Fintype.card V : ℝ) - 1 -
            2 * (((physicalTriggerSet net θ S).card + 2 * U.card : ℕ) : ℝ))
            ((physicalOrdinarySet net θ S).card - U.card)) := by
  have H : ExactBankHyp (markedOwnedColumnData net emb θ)
      (physicalRequirementEndpoints net emb θ S hS hu)
      (fun e => physicalRequirementKey net θ e.val)
      (physicalTriggerSet net θ S) (physicalOrdinarySet net θ S) :=
    { hcol := fun e _ => rfl
      hrow := fun e _ j t => emb.disjoint (net.row e.val) j t
      htrigger := fun e he =>
        physicalRequirementKey_trigger_empty net θ e.val (Finset.mem_filter.mp he).2
      hordinary := fun e he => by
        obtain ⟨p,hp⟩ := (Finset.mem_filter.mp he).2
        exact physicalRequirementKey_ordinary_not_occupied net θ e.val p hp (hu e.val e.property)
      hfree := fun e he i t ht => by
        obtain ⟨p,hp⟩ := (Finset.mem_filter.mp he).2
        change emb.rowVertex (net.row e.val) ≠ emb.rowVertex (net.row (canonicalEdge net θ.1 i t))
        intro hh
        exact physical_ordinary_row_not_owned net θ e.val p hp i t ht
          (emb.rowVertex.injective hh).symm
      hFO := physicalTrigger_ordinary_disjoint net θ S }
  have P : PinHyp (markedOwnedColumnData net emb θ)
      (physicalRequirementEndpoints net emb θ S hS hu) (physicalTriggerSet net θ S) :=
    { htf := fun e he i t ht => by
        change emb.rowVertex (net.row e.val) ≠ emb.rowVertex (net.row (canonicalEdge net θ.1 i t))
        intro hh
        exact physical_trigger_row_not_owned net θ e.val (Finset.mem_filter.mp he).2 i t ht
          (emb.rowVertex.injective hh).symm
      hown := fun i j t s ht hs hr =>
        physical_owned_rows_distinct net θ i j t s ht hs (emb.rowVertex.injective hr) }
  exact marked_bank_exact H P

end PoissonReserve.Paper1
