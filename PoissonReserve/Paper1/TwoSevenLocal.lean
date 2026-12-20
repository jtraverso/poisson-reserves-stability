module

public import PoissonReserve.Paper1.TwoSevenBlocks

/-!
# Local facts for supports of two-block networks

Field lemmas for the restriction of a physical incidence to a compatible support, the two
possible requesters of an edge, and the distinct slots and columns inside one block.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

omit [Fintype E] in
theorem prod_subtype_dite (S : Finset E) (φ : S → ℝ) :
    ∏ x : S, φ x = ∏ y ∈ S, (if h : y ∈ S then φ ⟨y, h⟩ else 1) := by
  rw [← Finset.prod_coe_sort S]
  apply Finset.prod_congr rfl
  intro x _
  simp [x.property]

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R] in
theorem two_block_req_cases (net : PhysicalIncidence E B R) (b₀ b₁ : B)
    (hB : (Finset.univ : Finset B) = {b₀, b₁}) (e : E) (he : net.source e = b₀) :
    net.requester e = none ∨ net.requester e = some b₁ := by
  cases h : net.requester e with
  | none => exact Or.inl rfl
  | some b =>
      have hb : b ∈ (Finset.univ : Finset B) := Finset.mem_univ b
      rw [hB] at hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (net.noLoop e (by rw [h, he])).elim
      · exact Or.inr (by rw [Finset.mem_singleton.mp hb])

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem compat_slot_ne (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) (e f : E) (heS : e ∈ S) (hfS : f ∈ S)
    (hef : e ≠ f) (b : B) (he : net.source e = b ∨ net.requester e = some b)
    (hf : net.source f = b ∨ net.requester f = some b) : net.slot b e ≠ net.slot b f :=
  fun h => (hS e heS f hfS hef).1 ((net.rowSlot b e f he hf).mp h)

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem compat_col_ne (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) (e f : E) (heS : e ∈ S) (hfS : f ∈ S)
    (hef : e ≠ f) (hsrc : net.source e = net.source f) : net.column e ≠ net.column f := by
  rcases (hS e heS f hfS hef).2 with h | h
  · exact (h hsrc).elim
  · exact h

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
@[simp] theorem restrict_source (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) (x : S) :
    (restrictIncidence net S hS).source x = net.source x.val := rfl

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
@[simp] theorem restrict_requester (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) (x : S) :
    (restrictIncidence net S hS).requester x = net.requester x.val := rfl

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
@[simp] theorem restrict_column (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) (x : S) :
    (restrictIncidence net S hS).column x = net.column x.val := rfl

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
@[simp] theorem restrict_slot (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) (b : B) (x : S) :
    (restrictIncidence net S hS).slot b x = net.slot b x.val := rfl

end PoissonReserve.Paper1
