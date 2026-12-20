module

public import PoissonReserve.ConcreteBlockSampler
public import PoissonReserve.PhysicalRestriction

/-!
# P8: the physical eight-block network of the degree-two witness (R028 §3)

Eight complete `K_{3,2}` blocks `0,…,7`.  Shared rows, oriented by the selected source
edge, are `(0,1),(1,0),(0,2),(1,3),(2,4),(2,5),(3,6),(3,7)`; blocks `4,5,6,7` have two
private rows each.  Every block uses its three row slots.

* `wNet : CompletePhysicalIncidence WE WB WR` is the complete physical network (48 edges,
  16 rows); every axiom is checked by `decide +kernel` on the finite incidence data.
* `wEdge : Fin 16 → WE` lists the 16 selected edges of R028: the two reverse edges,
  the edges to the branching blocks, the edges to the leaves and the eight private edges.
  They are pairwise compatible (`wSupport_compatible`).
* `wEmb d` embeds rows and columns into the bank `Fin (d+1)` for `d ≥ 31`; for odd `d`
  the bank has a perfect matching (`bankState_nonempty`).
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1.WitnessP8
open R019

abbrev WB := Fin 8
abbrev WR := Fin 16
/-- An edge is `(block, local slot, column)`. -/
abbrev WE := Fin 8 × Fin 3 × Fin 2

/-- Row occupying local slot `s` of block `b`. -/
def rowAtN : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 5
  | 3, 0 => 3 | 3, 1 => 6 | 3, 2 => 7
  | 4, 0 => 4 | 4, 1 => 8 | 4, 2 => 9
  | 5, 0 => 5 | 5, 1 => 10 | 5, 2 => 11
  | 6, 0 => 6 | 6, 1 => 12 | 6, 2 => 13
  | 7, 0 => 7 | 7, 1 => 14 | 7, 2 => 15
  | _, _ => 0

/-- The two blocks of a row (equal for private rows); the first one is the label owner. -/
def rowFstN : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3
  | 8 => 4 | 9 => 4 | 10 => 5 | 11 => 5 | 12 => 6 | 13 => 6 | 14 => 7 | 15 => 7
  | _ => 0

def rowSndN : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 8 => 4 | 9 => 4 | 10 => 5 | 11 => 5 | 12 => 6 | 13 => 6 | 14 => 7 | 15 => 7
  | _ => 0

def rowAt (b : WB) (s : Fin 3) : WR := ⟨rowAtN b.val s.val % 16, Nat.mod_lt _ (by norm_num)⟩
def rowFst (r : WR) : WB := ⟨rowFstN r.val % 8, Nat.mod_lt _ (by norm_num)⟩
def rowSnd (r : WR) : WB := ⟨rowSndN r.val % 8, Nat.mod_lt _ (by norm_num)⟩

def slotOf (b : WB) (r : WR) : Fin 3 :=
  if rowAt b 0 = r then 0 else if rowAt b 1 = r then 1 else 2

def wRow (e : WE) : WR := rowAt e.1 e.2.1

def wRequester (e : WE) : Option WB :=
  if (wRow e).val < 8 then
    some (if rowFst (wRow e) = e.1 then rowSnd (wRow e) else rowFst (wRow e))
  else none

def wLabel (e : WE) : Bool := decide (rowFst (wRow e) = e.1)

def wShared (r : WR) : Bool := decide (r.val < 8)

theorem rowAt_inj : ∀ (b : WB) (s t : Fin 3), rowAt b s = rowAt b t → s = t := by
  decide +kernel

theorem wEdge_ext : ∀ e f : WE, e.1 = f.1 → e.2.2 = f.2.2 → wRow e = wRow f → e = f := by
  rintro ⟨b, s, c⟩ ⟨b', s', c'⟩ h1 h2 h3
  simp only at h1 h2
  subst h1; subst h2
  have := rowAt_inj b s s' h3
  subst this; rfl

/-- The physical incidence of the witness network. -/
def wPhys : PhysicalIncidence WE WB WR where
  source e := e.1
  requester := wRequester
  column e := e.2.2
  slot b e := slotOf b (wRow e)
  row := wRow
  label := wLabel
  rowShared := wShared
  noLoop := by decide +kernel
  requesterShared := by decide +kernel
  labelSameSource := by decide +kernel
  labelDistinctSource := by decide +kernel
  otherRequester := by decide +kernel
  requesterSameSource := by decide +kernel
  rowSlot := by decide +kernel
  edge_ext := wEdge_ext

theorem slotOf_rowAt : ∀ (b : WB) (s : Fin 3), slotOf b (rowAt b s) = s := by decide +kernel

/-- The complete eight-block network. -/
def wNet : CompletePhysicalIncidence WE WB WR where
  toPhysicalIncidence := wPhys
  complete b r c := ⟨(b, r, c), rfl, slotOf_rowAt b r, rfl⟩

/-! ## The sixteen selected edges -/

def wEdgeN : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0) | 1 => (1, 1, 0) | 2 => (0, 2, 1) | 3 => (1, 2, 1)
  | 4 => (2, 1, 0) | 5 => (2, 2, 1) | 6 => (3, 1, 0) | 7 => (3, 2, 1)
  | 8 => (4, 1, 0) | 9 => (4, 2, 1) | 10 => (5, 1, 0) | 11 => (5, 2, 1)
  | 12 => (6, 1, 0) | 13 => (6, 2, 1) | 14 => (7, 1, 0) | 15 => (7, 2, 1)
  | _ => (0, 0, 0)

def wEdge (i : Fin 16) : WE :=
  (⟨(wEdgeN i.val).1 % 8, Nat.mod_lt _ (by norm_num)⟩,
    ⟨(wEdgeN i.val).2.1 % 3, Nat.mod_lt _ (by norm_num)⟩,
    ⟨(wEdgeN i.val).2.2 % 2, Nat.mod_lt _ (by norm_num)⟩)

theorem wEdge_injective : Function.Injective wEdge := by
  have h : ∀ i j : Fin 16, wEdge i = wEdge j → i = j := by decide +kernel
  exact fun i j hij => h i j hij

def wEdgeEmb : Fin 16 ↪ WE := ⟨wEdge, wEdge_injective⟩

/-- The support of the witness: the sixteen selected edges. -/
def wSupport : Finset WE := Finset.univ.map wEdgeEmb

theorem mem_wSupport (e : WE) : e ∈ wSupport ↔ ∃ i, wEdge i = e := by
  simp [wSupport, wEdgeEmb]

theorem wEdge_pair_compatible :
    ∀ i j : Fin 16, i ≠ j → physicalCompatible wNet.toPhysicalIncidence (wEdge i) (wEdge j) := by
  unfold physicalCompatible
  decide +kernel

theorem wSupport_compatible :
    compatibleSet (physicalCompatible wNet.toPhysicalIncidence) wSupport := by
  intro e he f hf hef
  obtain ⟨i, rfl⟩ := (mem_wSupport e).1 he
  obtain ⟨j, rfl⟩ := (mem_wSupport f).1 hf
  exact wEdge_pair_compatible i j (fun h => hef (h ▸ rfl))

/-! ## Source and requester of the selected edges -/

def srcW (i : Fin 16) : WB := (wEdge i).1

def reqW (i : Fin 16) : Option WB := wRequester (wEdge i)


/-! ## The bank -/

/-- Rows go to `0,…,15`, columns to `16,…,31`. -/
def wEmb (d : ℕ) (hd : 31 ≤ d) : PhysicalVertexEmbedding WB WR (Fin (d+1)) where
  rowVertex := ⟨fun r => ⟨r.val, by omega⟩, by
    intro r s h; exact Fin.ext (by simpa using congrArg Fin.val h)⟩
  columnVertex := ⟨fun p => ⟨16 + 2 * p.1.val + (if p.2 then 1 else 0), by
      have := p.1.isLt; split_ifs <;> omega⟩, by
    rintro ⟨b, t⟩ ⟨c, u⟩ h
    have hv := congrArg Fin.val h
    simp only at hv
    have hb : b = c := by
      apply Fin.ext
      cases t <;> cases u <;> simp at hv <;> omega
    subst hb
    have ht : t = u := by cases t <;> cases u <;> simp_all
    rw [ht]⟩
  disjoint r b t := by
    intro h
    have hv := congrArg Fin.val h
    change r.val = 16 + 2 * b.val + (if t then 1 else 0) at hv
    have := r.isLt
    split_ifs at hv <;> omega

/-- An odd `d` gives a perfect matching of `Fin (d+1)`: `v ↦ d - v`. -/
theorem bankState_nonempty (d : ℕ) (hodd : d % 2 = 1) : Nonempty (BankState (Fin (d+1))) :=
  ⟨⟨Fin.rev, Fin.rev_involutive, by
    intro v hv
    rw [Fin.ext_iff, Fin.val_rev] at hv
    omega⟩⟩

end PoissonReserve.Paper1.WitnessP8
