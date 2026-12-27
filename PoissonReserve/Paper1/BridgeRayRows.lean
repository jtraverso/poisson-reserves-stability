module

public import PoissonReserve.Paper1.BridgeRayCheck

@[expose] public section

namespace PoissonReserve.Paper1.RayCert

/-- Check a consecutive block of rows. The final size check is separate. -/
def rowsBlockOk (lines : List (Nat × PriceR Int)) (pw : List Nat) (s : Nat) :
    Nat → List (List (List Nat)) → Bool
  | _, [] => true
  | b, row :: rest => colsOk lines pw s b 0 row && rowsBlockOk lines pw s (b + 1) rest

theorem rowsOk_appendBlock {lines : List (Nat × PriceR Int)} {pw : List Nat}
    {s b : Nat} {front rest : List (List (List Nat))}
    (hf : rowsBlockOk lines pw s b front = true)
    (hr : rowsOk lines pw s (b + front.length) rest = true) :
    rowsOk lines pw s b (front ++ rest) = true := by
  induction front generalizing b with
  | nil => simpa using hr
  | cons row front ih =>
    simp only [rowsBlockOk, Bool.and_eq_true] at hf
    simp only [List.cons_append, rowsOk, Bool.and_eq_true]
    refine ⟨hf.1, ih hf.2 ?_⟩
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

def rowsBlocksOk (lines : List (Nat × PriceR Int)) (pw : List Nat) (s : Nat) :
    Nat → List (List (List (List Nat))) → Bool
  | b, [] => decide (3 * s < 4 * b)
  | b, rows :: rest =>
      rowsBlockOk lines pw s b rows && rowsBlocksOk lines pw s (b + rows.length) rest

theorem rowsBlocksOk_cons {lines : List (Nat × PriceR Int)} {pw : List Nat}
    {s b n : Nat} {front : List (List (List Nat))} {rest : List (List (List (List Nat)))}
    (hf : rowsBlockOk lines pw s b front = true)
    (hn : b + front.length = n) (hr : rowsBlocksOk lines pw s n rest = true) :
    rowsBlocksOk lines pw s b (front :: rest) = true := by
  simp only [rowsBlocksOk, hn, Bool.and_eq_true]
  exact ⟨hf, hr⟩

theorem rowsOk_flatten {lines : List (Nat × PriceR Int)} {pw : List Nat} {s b : Nat}
    {blocks : List (List (List (List Nat)))} (h : rowsBlocksOk lines pw s b blocks = true) :
    rowsOk lines pw s b blocks.flatten = true := by
  induction blocks generalizing b with
  | nil => exact h
  | cons front rest ih =>
    simp only [rowsBlocksOk, Bool.and_eq_true] at h
    exact rowsOk_appendBlock h.1 (ih h.2)

def sizeBankOk (s : Nat) (pwW pwO dR : List Nat) : Bool :=
  decide (pwW.length = 2 * s - 1) && decide (pwO.length = 2 * s - 1) &&
    decide (dR.length = 2 * s - 1) &&
    (List.range (2 * s - 1)).all (fun k =>
      decide (13 ≤ dR.getD k 0) && decide (2 * (k + 2) ≤ dR.getD k 0 + 1) &&
        ((pwW.getD k 0 != 0 && bankOk (dR.getD k 0) (k + 2) (pwW.getD k 0)) ||
          (pwO.getD k 0 != 0 && bankOk (dR.getD k 0) (k + 2) (pwO.getD k 0))))

theorem sizeOk_of_blocks {lines : List (Nat × PriceR Int)} {s : Nat}
    {blocks : List (List (List (List Nat)))} {pwW pwO dR : List Nat}
    (hb : sizeBankOk s pwW pwO dR = true)
    (hr : rowsBlocksOk lines pwW s 0 blocks = true)
    (ho : kLoop (kfO s) s (2 * s) pwO 0 SC SC = true) :
    sizeOk lines s blocks.flatten pwW pwO dR = true := by
  change (sizeBankOk s pwW pwO dR && rowsOk lines pwW s 0 blocks.flatten &&
    kLoop (kfO s) s (2 * s) pwO 0 SC SC) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨hb, rowsOk_flatten hr⟩, ho⟩

end PoissonReserve.Paper1.RayCert
