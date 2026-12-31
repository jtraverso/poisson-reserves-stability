import Averaging
import IntegratedLaw

noncomputable section
namespace ResidualHall.General
open Finset PoissonReserve PoissonReserve.R019
open ResidualHall.Private (draw proposal marked project_product project_private)
set_option maxHeartbeats 3000000

variable {s : ℕ} [NeZero s] [hs : Fact (3 ≤ s)]
local notation "I" => (Fin s)
local notation "CycE" => (I × Fin 3 × Fin 2)
local notation "CycR" => (I ⊕ I)
def cycRow (e : CycE) : CycR :=
  if e.2.1 = 0 then Sum.inl e.1 else if e.2.1 = 1 then Sum.inr (e.1 - 1) else Sum.inr e.1

def cycRequester (e : CycE) : Option (I) :=
  if e.2.1 = 0 then none else if e.2.1 = 1 then some (e.1 - 1) else some (e.1 + 1)

def cycSlot (b : I) (e : CycE) : Fin 3 :=
  if e.1 = b then e.2.1 else if e.2.1 = 1 then 2 else 1

/-- Row of slot `k` of block `b`. -/
def cycRowOf (b : I) (k : Fin 3) : CycR :=
  if k = 0 then Sum.inl b else if k = 1 then Sum.inr (b - 1) else Sum.inr b

def cycTouch (b : I) (e : CycE) : Prop := e.1 = b ∨ cycRequester e = some b

theorem nz1 : (1 : I) ≠ 0 := by
  have h := hs.out
  simp
  omega

theorem prev_ne (i : I) : i-1 ≠ i := by
  intro h
  exact nz1 (sub_eq_self.mp h)

theorem next_ne (i : I) : i+1 ≠ i := by
  intro h
  exact nz1 (add_left_cancel (h.trans (add_zero i).symm))

theorem cycRowOf_injective : ∀ b : I, ∀ k k' : Fin 3, cycRowOf b k = cycRowOf b k' → k = k' := by
  intro b i j
  fin_cases i <;> fin_cases j <;> simp [cycRowOf,Ne.symm (prev_ne b)]
  have := hs.out
  omega

theorem cyc_row_slot : ∀ b : I, ∀ e : CycE, cycTouch b e → cycRow e = cycRowOf b (cycSlot b e) := by
  rintro b ⟨i,j,k⟩ (h|h)
  · subst b; simp [cycRow,cycSlot,cycRowOf]
  · fin_cases j <;> simp [cycRequester] at h
    · subst b; simp [cycSlot,cycRow,cycRowOf,Ne.symm (prev_ne i)]
    · subst b; simp [cycSlot,cycRow,cycRowOf,Ne.symm (next_ne i)]

def cycLabel (e : CycE) : Bool := decide (e.2.1 = 2)

theorem cyc_noLoop : ∀ e : CycE, cycRequester e ≠ some e.1 := by
  rintro ⟨i,j,k⟩
  fin_cases j <;> simp [cycRequester]
  all_goals have := hs.out; omega

omit hs in
theorem cyc_requesterShared : ∀ e : CycE, (cycRequester e).isSome = (cycRow e).isRight := by
  rintro ⟨i,j,k⟩
  fin_cases j <;> simp [cycRequester,cycRow]

theorem sameSlot {e f : CycE} (h : cycRow e = cycRow f) (g : e.1 = f.1) : e.2.1 = f.2.1 := by
  apply cycRowOf_injective e.1
  change cycRowOf e.1 e.2.1 = cycRowOf f.1 f.2.1 at h
  rwa [← g] at h

theorem cyc_labelSameSource : ∀ e f : CycE, cycRow e = cycRow f → e.1 = f.1 →
    cycLabel e = cycLabel f := by
  intro e f h g; simp [cycLabel,sameSlot h g]

omit hs in
theorem differing (e f : CycE) (h : cycRow e = cycRow f) (g : e.1 ≠ f.1) :
    cycLabel e ≠ cycLabel f ∧ cycRequester e = some f.1 := by
  obtain ⟨i,j,k⟩ := e
  obtain ⟨a,b,c⟩ := f
  change i ≠ a at g
  fin_cases j <;> fin_cases b <;> simp [cycRow,cycLabel,cycRequester,g] at h ⊢
  all_goals first | exact h | exact (eq_sub_iff_add_eq.mp h)

theorem cyc_requesterSameSource : ∀ e f : CycE, cycRow e = cycRow f → e.1 = f.1 →
    cycRequester e = cycRequester f := by
  intro e f h g; simp [cycRequester,sameSlot h g,g]

def cycleIncidence : PhysicalIncidence CycE (I) CycR where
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
  labelDistinctSource := fun i j h g => (differing i j h g).1
  otherRequester := fun i j h g => (differing i j h g).2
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

def cycleNet : CompletePhysicalIncidence CycE (I) CycR where
  toPhysicalIncidence := cycleIncidence
  complete b r c := ⟨(b, r, c), rfl, by simp [cycleIncidence, cycSlot], rfl⟩

variable (d : ℕ)
local notation "CycV" => (CycR ⊕ ((I × Bool) ⊕ Fin (d+1-4*s)))
local notation "Aux" => (MarkedAuxiliary I CycR)
local notation "Sample" => (MarkedRescueSample I CycR CycV)
local notation "Bank" => (BankState CycV)

def cycleEmb : PhysicalVertexEmbedding I CycR CycV where
  rowVertex := Function.Embedding.inl
  columnVertex := Function.Embedding.inl.trans Function.Embedding.inr
  disjoint r b t := by simp

variable [size : Fact (4*s ≤ d+1)] [odd : Fact (Odd d)]
omit [NeZero s] hs odd in
theorem card_vertices : Fintype.card CycV = d+1 := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have := size.out
  omega

omit [NeZero s] hs in
theorem has_bank : Nonempty Bank :=
  bankState_nonempty_of_odd_parameter (V := CycV) d (card_vertices d) (Nat.odd_iff.mp odd.out)

end ResidualHall.General
