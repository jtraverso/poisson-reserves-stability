module

public import PoissonReserve.Paper1.WarmSplit

/-!
# Chunked checks of the cells and pieces of a profile certificate

The kernel keeps a cache for the whole declaration it checks, so its memory grows with the number
of steps a single `decide` runs through. Here a walk is cut into segments of `n` steps; segment `k`
is its own declaration (`chunk`) and `of_chunks` glues them. Each segment starts from the recorded
state at the end of the previous one, so no segment depends on another being evaluated.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-! ## Open segments -/

section part
variable {α : Type} (step : St → ℚ → St → α → Bool) (hi : α → ℚ)

/-- An open segment of a walk: consecutive steps from `(σ, s)` ending exactly at `(σe, se)`. -/
def partSt : St → ℚ → List St → List α → St → ℚ → Bool
  | σ, s, [], [], σe, se => decide (σ = σe) && decide (s = se)
  | σ, s, σ' :: ss, c :: cs, σe, se => step σ s σ' c && partSt σ' (hi c) ss cs σe se
  | _, _, _, _, _, _ => false

/-- A walk whose consecutive steps are `step`, closed by `last` on its final element. -/
def closedSt (last : St → ℚ → St → α → Bool) : St → ℚ → List St → List α → Bool
  | σ, s, [σ'], [c] => last σ s σ' c
  | σ, s, σ' :: ss, c :: c' :: cs => step σ s σ' c && closedSt last σ' (hi c) ss (c' :: cs)
  | _, _, _, _ => false

theorem closedSt_nil_right (last : St → ℚ → St → α → Bool) (σ : St) (s : ℚ) (ss : List St) :
    closedSt step hi last σ s ss [] = false := by
  cases ss with
  | nil => rfl
  | cons a l => cases l <;> rfl

theorem closedSt_append (last : St → ℚ → St → α → Bool) :
    ∀ (cs : List α) (ss : List St) (σ : St) (s : ℚ) (σe : St) (se : ℚ) (ss' : List St)
      (cs' : List α), partSt step hi σ s ss cs σe se = true →
      closedSt step hi last σe se ss' cs' = true →
      closedSt step hi last σ s (ss ++ ss') (cs ++ cs') = true
  | [], [], σ, s, σe, se, ss', cs', h1, h2 => by
    simp only [partSt, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | [], _ :: _, _, _, _, _, _, _, h1, _ => by simp [partSt] at h1
  | _ :: _, [], _, _, _, _, _, _, h1, _ => by simp [partSt] at h1
  | c :: cs, σ' :: ss, σ, s, σe, se, ss', cs', h1, h2 => by
    simp only [partSt, Bool.and_eq_true] at h1
    obtain ⟨hst, hrest⟩ := h1
    have ih := closedSt_append last cs ss σ' (hi c) σe se ss' cs' hrest h2
    rcases hcs : cs ++ cs' with _ | ⟨c', cs''⟩
    · rw [hcs, closedSt_nil_right] at ih; exact absurd ih (by simp)
    · rw [hcs] at ih
      simp only [List.cons_append, hcs]
      simp only [closedSt, hst, ih, Bool.and_self]

/-- A walk still to be checked: its start and its remaining states and items. -/
structure WS (α : Type) where
  (σ : St) (s : ℚ) (ss : List St) (cs : List α)

/-- Skip the first `n` steps; the new start is the recorded state of the last one skipped. -/
def WS.adv (n : ℕ) (w : WS α) : WS α :=
  ⟨((w.ss.take n).getLast?).getD w.σ, (((w.cs.take n).getLast?).map hi).getD w.s,
    w.ss.drop n, w.cs.drop n⟩

end part

private theorem advanceLast {α β : Type} (l : List α) (a b : ℕ) (f : α → β) (z : β) :
    ((((l.drop a).take b).getLast?).map f).getD (((l.take a).getLast?).map f |>.getD z) =
      (((l.take (a + b)).getLast?).map f).getD z := by
  rw [List.take_add, List.getLast?_append]
  cases ((l.drop a).take b).getLast? <;> rfl

theorem WS.adv_comp_eq {α : Type} (hi : α → ℚ) (a b : ℕ) (w : WS α) :
    WS.adv hi b (WS.adv hi a w) = WS.adv hi (a + b) w := by
  cases w with
  | mk σ s ss cs =>
    simp only [WS.adv, List.drop_drop]
    congr 1
    · simpa using advanceLast ss a b id σ
    · exact advanceLast cs a b hi s

theorem WS.adv_iterate_eq {α : Type} (hi : α → ℚ) (n k : ℕ) (w : WS α) :
    (WS.adv hi n)^[k] w = WS.adv hi (k * n) w := by
  induction k with
  | zero =>
    simp [WS.adv]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, WS.adv_comp_eq, Nat.succ_mul]

section part
variable {α : Type} (step : St → ℚ → St → α → Bool) (hi : α → ℚ)

/-- The first `n` steps form an open segment. -/
def WS.chunk (n : ℕ) (w : WS α) : Bool :=
  partSt step hi w.σ w.s (w.ss.take n) (w.cs.take n) (WS.adv hi n w).σ (WS.adv hi n w).s

def WS.closed (last : St → ℚ → St → α → Bool) (w : WS α) : Bool :=
  closedSt step hi last w.σ w.s w.ss w.cs

theorem WS.of_chunk (last : St → ℚ → St → α → Bool) (n : ℕ) (w : WS α)
    (h1 : WS.chunk step hi n w = true) (h2 : WS.closed step hi last (WS.adv hi n w) = true) :
    WS.closed step hi last w = true := by
  have := closedSt_append step hi last _ _ _ _ _ _ _ _ h1 h2
  simpa [WS.closed, WS.adv, List.take_append_drop] using this

/-- **Gluing.** Chunks `0, …, m-1` and the closed rest after them give the whole walk. -/
theorem WS.of_chunks (last : St → ℚ → St → α → Bool) (n : ℕ) :
    ∀ (m : ℕ) (w : WS α), (∀ k < m, WS.chunk step hi n ((WS.adv hi n)^[k] w) = true) →
      WS.closed step hi last ((WS.adv hi n)^[m] w) = true → WS.closed step hi last w = true
  | 0, w, _, h => by simpa using h
  | m + 1, w, hc, h => by
    refine WS.of_chunk step hi last n w (by simpa using hc 0 (by omega)) ?_
    refine WS.of_chunks last n m (WS.adv hi n w) (fun k hk => ?_) ?_
    · have := hc (k + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    · rwa [Function.iterate_succ_apply] at h

end part

/-! ## Cells and pieces as closed walks -/

def cellStep (g S0 err : ℚ) (hs : List (ℚ × ℚ)) (σ : St) (s : ℚ) (σ' : St) (c : Cell) : Bool :=
  decide (c.l = s) && stepOK hs c.l σ σ' && cellFast g S0 err (σ'.agg hs) c

def cellLast (g S0 err : ℚ) (hs : List (ℚ × ℚ)) (σ : St) (s : ℚ) (σ' : St) (c : Cell) : Bool :=
  decide (c.l = s) && decide (c.h = 2) && stepOK hs c.l σ σ' && cellFast g S0 err (σ'.agg hs) c

def pieceStep (f : ℕ) (pr : Prof) (σ : St) (s : ℚ) (σ' : St) (pc : Piece) : Bool :=
  decide (pc.l = s) && stepOK pr.hs pc.l σ σ' && pieceFast f pr (σ'.agg pr.hs) pc

def pieceLast (f : ℕ) (pr : Prof) (σ : St) (s : ℚ) (σ' : St) (pc : Piece) : Bool :=
  decide (pc.l = s) && decide (pc.h = 2) && decide (σ'.k = pr.hs.length) &&
    stepOK pr.hs pc.l σ σ' && pieceFast f pr (σ'.agg pr.hs) pc

theorem cellsSt_eq (g S0 err : ℚ) (hs : List (ℚ × ℚ)) :
    ∀ (σ : St) (s : ℚ) (ss : List St) (cs : List Cell),
      cellsSt g S0 err hs σ s ss cs =
        closedSt (cellStep g S0 err hs) Cell.h (cellLast g S0 err hs) σ s ss cs
  | _, _, [], [] => rfl
  | _, _, [], _ :: _ => by cases ‹List Cell› <;> rfl
  | _, _, _ :: _, [] => by
    rename_i a l; cases l <;> rfl
  | _, _, [_], [_] => rfl
  | _, _, [_], _ :: _ :: _ => by simp [cellsSt, closedSt]
  | _, _, _ :: _ :: _, [_] => by simp [cellsSt, closedSt]
  | σ, s, σ' :: σ'' :: ss, c :: c' :: cs => by
    simp only [cellsSt, closedSt, cellStep]
    rw [cellsSt_eq g S0 err hs σ' c.h (σ'' :: ss) (c' :: cs)]

theorem walkSt_eq (f : ℕ) (pr : Prof) :
    ∀ (σ : St) (s : ℚ) (ss : List St) (ps : List Piece),
      walkSt f pr σ s ss ps = closedSt (pieceStep f pr) Piece.h (pieceLast f pr) σ s ss ps
  | _, _, [], [] => rfl
  | _, _, [], _ :: _ => by cases ‹List Piece› <;> rfl
  | _, _, _ :: _, [] => by
    rename_i a l; cases l <;> rfl
  | _, _, [_], [_] => rfl
  | _, _, [_], _ :: _ :: _ => by simp [walkSt, closedSt]
  | _, _, _ :: _ :: _, [_] => by simp [walkSt, closedSt]
  | σ, s, σ' :: σ'' :: ss, c :: c' :: cs => by
    simp only [walkSt, closedSt, pieceStep]
    rw [walkSt_eq f pr σ' c.h (σ'' :: ss) (c' :: cs)]

/-- The cells of a certificate as a walk still to be checked. -/
def cellsWS (c : Cert) (ss : List St) : WS Cell := ⟨St.init c.A c.B, 0, ss, c.cells⟩
def piecesWS (c : Cert) (ss : List St) : WS Piece := ⟨St.init c.A c.B, 0, ss, c.pieces⟩

/-- Chunk `k` (of size `n`) of the cells. -/
def cellChunk (c : Cert) (ss : List St) (n k : ℕ) : Bool :=
  WS.chunk (cellStep c.g c.S0 c.err c.hs) Cell.h n (WS.adv Cell.h (k * n) (cellsWS c ss))

/-- The cells after the first `k` chunks of size `n`. -/
def cellRest (c : Cert) (ss : List St) (n k : ℕ) : Bool :=
  WS.closed (cellStep c.g c.S0 c.err c.hs) Cell.h (cellLast c.g c.S0 c.err c.hs)
    (WS.adv Cell.h (k * n) (cellsWS c ss))

def pieceChunk (c : Cert) (ss : List St) (n k : ℕ) : Bool :=
  WS.chunk (pieceStep c.fuel c.prof) Piece.h n (WS.adv Piece.h (k * n) (piecesWS c ss))

def pieceRest (c : Cert) (ss : List St) (n k : ℕ) : Bool :=
  WS.closed (pieceStep c.fuel c.prof) Piece.h (pieceLast c.fuel c.prof)
    (WS.adv Piece.h (k * n) (piecesWS c ss))

theorem certCells_of_chunks {c : Cert} {ss : List St} (n m : ℕ)
    (hc : ∀ k < m, cellChunk c ss n k = true) (hr : cellRest c ss n m = true) :
    certCells c ss = true := by
  have := WS.of_chunks (cellStep c.g c.S0 c.err c.hs) Cell.h (cellLast c.g c.S0 c.err c.hs) n m
    (cellsWS c ss)
    (fun k hk => by simpa only [cellChunk, WS.adv_iterate_eq] using hc k hk)
    (by simpa only [cellRest, WS.adv_iterate_eq] using hr)
  simpa [certCells, cellsSt_eq, WS.closed, cellsWS] using this

theorem certWalk_of_chunks {c : Cert} {ss : List St} (n m : ℕ)
    (hc : ∀ k < m, pieceChunk c ss n k = true) (hr : pieceRest c ss n m = true) :
    certWalk c ss = true := by
  have := WS.of_chunks (pieceStep c.fuel c.prof) Piece.h (pieceLast c.fuel c.prof) n m
    (piecesWS c ss)
    (fun k hk => by simpa only [pieceChunk, WS.adv_iterate_eq] using hc k hk)
    (by simpa only [pieceRest, WS.adv_iterate_eq] using hr)
  simpa [certWalk, walkSt_eq, WS.closed, piecesWS] using this

end PoissonReserve.Paper1
