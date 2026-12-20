module

public import PoissonReserve.ConcreteBlockSampler

/-!
# The cycle of 48 blocks `K_{3,2}` of the Paper 1 examples

Block `b` has its private row `inl b`, the shared rows `inr (b-1)` and `inr b`
(row `inr i` is requested by the blocks `i` and `i+1`) and two private columns.
Edges are `(b, k, c)`: block `b`, slot `k`, column `c`.
-/

@[expose] public section


namespace PoissonReserve.Paper1
open R019

abbrev CycE := Fin 48 × Fin 3 × Fin 2
abbrev CycR := Fin 48 ⊕ Fin 48

def cycRow (e : CycE) : CycR :=
  if e.2.1 = 0 then Sum.inl e.1 else if e.2.1 = 1 then Sum.inr (e.1 - 1) else Sum.inr e.1

def cycRequester (e : CycE) : Option (Fin 48) :=
  if e.2.1 = 0 then none else if e.2.1 = 1 then some (e.1 - 1) else some (e.1 + 1)

def cycSlot (b : Fin 48) (e : CycE) : Fin 3 :=
  if e.1 = b then e.2.1 else if e.2.1 = 1 then 2 else 1

/-- Row of slot `k` of block `b`. -/
def cycRowOf (b : Fin 48) (k : Fin 3) : CycR :=
  if k = 0 then Sum.inl b else if k = 1 then Sum.inr (b - 1) else Sum.inr b

def cycTouch (b : Fin 48) (e : CycE) : Prop := e.1 = b ∨ cycRequester e = some b

instance (b : Fin 48) (e : CycE) : Decidable (cycTouch b e) := by unfold cycTouch; infer_instance

theorem cycRowOf_injective : ∀ b : Fin 48, ∀ k k' : Fin 3, cycRowOf b k = cycRowOf b k' → k = k' := by
  decide +kernel

theorem cyc_row_slot : ∀ b : Fin 48, ∀ e : CycE, cycTouch b e → cycRow e = cycRowOf b (cycSlot b e) := by
  decide +kernel

def cycLabel (e : CycE) : Bool := decide (e.2.1 = 2)

theorem cyc_noLoop : ∀ e : CycE, cycRequester e ≠ some e.1 := by decide +kernel
theorem cyc_requesterShared : ∀ e : CycE, (cycRequester e).isSome = (cycRow e).isRight := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem cyc_labelSameSource : ∀ e f : CycE, cycRow e = cycRow f → e.1 = f.1 →
    cycLabel e = cycLabel f := by decide +kernel
set_option maxHeartbeats 0 in
theorem cyc_labelDistinctSource : ∀ e f : CycE, cycRow e = cycRow f → e.1 ≠ f.1 →
    cycLabel e ≠ cycLabel f := by decide +kernel
set_option maxHeartbeats 0 in
theorem cyc_otherRequester : ∀ e f : CycE, cycRow e = cycRow f → e.1 ≠ f.1 →
    cycRequester e = some f.1 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cyc_requesterSameSource : ∀ e f : CycE, cycRow e = cycRow f → e.1 = f.1 →
    cycRequester e = cycRequester f := by decide +kernel

def cycleIncidence : PhysicalIncidence CycE (Fin 48) CycR where
  source e := e.1
  requester := cycRequester
  column e := e.2.2
  slot := cycSlot
  row := cycRow
  label := cycLabel
  rowShared r := r.isRight
  noLoop := cyc_noLoop
  requesterShared := cyc_requesterShared
  labelSameSource := cyc_labelSameSource
  labelDistinctSource := cyc_labelDistinctSource
  otherRequester := cyc_otherRequester
  requesterSameSource := cyc_requesterSameSource
  rowSlot := by
    intro b e f he hf
    rw [cyc_row_slot b e he, cyc_row_slot b f hf]
    exact ⟨fun h => by rw [h], cycRowOf_injective b _ _⟩
  edge_ext := by
    rintro ⟨b, k, c⟩ ⟨b', k', c'⟩ hs hc h
    simp only at hs hc
    subst hs hc
    have : k = k' := cycRowOf_injective b k k' h
    subst this
    rfl

def cycleNet : CompletePhysicalIncidence CycE (Fin 48) CycR where
  toPhysicalIncidence := cycleIncidence
  complete b r c := ⟨(b, r, c), rfl, by simp [cycleIncidence, cycSlot], rfl⟩

abbrev CycV := CycR ⊕ (Fin 48 × Bool)

def cycleEmb : PhysicalVertexEmbedding (Fin 48) CycR CycV where
  rowVertex := Function.Embedding.inl
  columnVertex := Function.Embedding.inr
  disjoint r b t := by simp

theorem cycle_card_B : Fintype.card (Fin 48) = 48 := by simp
theorem cycle_card_V : Fintype.card CycV = 192 := by simp

/-- The resource `{u_i c_i^0}`: one private edge per block. -/
def cycleResource : Finset CycE := Finset.univ.map ⟨fun i => (i, 0, 0), fun i j h => by simpa using h⟩

theorem cycleResource_card : cycleResource.card = 48 := by simp [cycleResource]

/-- Its first 24 and last 24 edges (costs 1 and 2 in the P12 example). -/
def cycleLow : Finset CycE := (Finset.univ.filter fun i : Fin 48 => i.val < 24).map
  ⟨fun i => (i, 0, 0), fun i j h => by simpa using h⟩
def cycleHigh : Finset CycE := (Finset.univ.filter fun i : Fin 48 => 24 ≤ i.val).map
  ⟨fun i => (i, 0, 0), fun i j h => by simpa using h⟩

theorem cycleLow_card : cycleLow.card = 24 := by rw [cycleLow, Finset.card_map]; rfl
theorem cycleHigh_card : cycleHigh.card = 24 := by rw [cycleHigh, Finset.card_map]; rfl

theorem cycle_disjoint : Disjoint cycleLow cycleHigh := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [cycleLow, cycleHigh, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    at h1 h2
  obtain ⟨i, hi, rfl⟩ := h1
  obtain ⟨j, hj, hji⟩ := h2
  have : j = i := by simpa using hji
  subst this
  omega

end PoissonReserve.Paper1
