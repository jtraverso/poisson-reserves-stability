module

public import PoissonReserve.Paper1.WarmChunk
public import PoissonReserve.Paper1.VertexCertJ

/-!
# Chunked checks of certificates with jumps

The cells and pieces of a certificate with jumps (`certOKJ`) are checked as closed walks over the
recorded hinge aggregates (`St`), cut into chunks exactly as in `WarmChunk`. A cell is checked on
the aggregate with its intercept shifted by the jumps up to the cell (`cellFastJ`); a piece adds
the polynomials of its passed jumps (`pieceFastJ`).
-/

@[expose] public section


namespace PoissonReserve.Paper1

theorem interOf_shift (A S : ℚ) (P : List (ℚ × ℚ)) : interOf (A + S) P = interOf A P + S := by
  unfold interOf; ring

/-! ## Cells -/

def cellFastJ (g S0 err : ℚ) (js : List (ℚ × ℚ)) (st : Agg) (c : Cell) : Bool :=
  cellFast g S0 err { st with inter := st.inter + shiftQ js c.l } c && noJumpIn js c.l c.h

theorem cellFastJ_lt {g S0 err : ℚ} {js : List (ℚ × ℚ)} {st : Agg} {c : Cell}
    (h : cellFastJ g S0 err js st c = true) : c.l < c.h := by
  simp only [cellFastJ, Bool.and_eq_true] at h
  exact cellFast_lt h.1

theorem cellFastJ_good {g S0 A B err : ℚ} {hs js : List (ℚ × ℚ)} (hsort : sortedPos hs = true)
    {st : Agg} {P : List (ℚ × ℚ)} {c : Cell} (hinv : st.Inv A B hs P)
    (hP : ∀ p ∈ P, p.2 ≤ c.l) (h : cellFastJ g S0 err js st c = true) :
    cellGoodJ g S0 A B err hs js c = true := by
  simp only [cellFastJ, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  set S := shiftQ js c.l
  have hinv' : ({ st with inter := st.inter + S, I := Ipoly (A + S) B P } : Agg).Inv
      (A + S) B hs P := by
    obtain ⟨a1, a2, -, a4, a5, a6, a7⟩ := hinv
    exact ⟨a1, a2, rfl, by rw [interOf_shift, ← a4], a5, a6, a7⟩
  have h1' : cellFast g S0 err ({ st with inter := st.inter + S, I := Ipoly (A + S) B P } : Agg) c
      = true := h1
  have := cellFast_good hsort hinv' hP (cellFast_lt h1') h1'
  simp only [cellGoodJ, h2, Bool.and_true]
  exact this

/-! ## Pieces -/

def pieceFastJ (f : ℕ) (pr : Prof) (js : List (ℚ × ℚ)) (st : Agg) (pc : Piece) : Bool :=
  decide (st.k = pc.k) && headGe st.Q pc.h &&
  decide (pc.l < pc.h) && decide (0 ≤ pc.l) && decide (pc.h ≤ 2) &&
  noJumpIn js pc.l pc.h && js.all (fun p => decide (0 ≤ p.1)) &&
  decide (0 ≤ pc.B1) && decide (pc.B0 + pr.err + (js.map fun p => |p.2|).sum / 2 ≤ pr.A / 2) &&
  decide (0 ≤ pr.err) &&
  decide (0 ≤ pr.C) && decide (0 ≤ pr.u0) && decide (0 ≤ pr.u1) && decide (0 < pr.u) &&
  certRec f (integralP (addP st.I (jQ (passedJ js pc.l))) pc.A0 pc.A1) pc.l pc.h &&
  (if pc.l < pr.u then
    certRec f (tailTP (addP (addP st.I (jQ (passedJ js pc.l))) (negX (jD (passedJ js pc.l))))
      pr.A st.inter st.slope pr.err st.neg st.mom pc.A0 pc.A1 pc.B0 pc.B1 pr.C pr.u0 pr.u1)
      pc.l (min pc.h pr.u) else true) &&
  (if pr.u < pc.h then
    certRec f (tailUP (addP (addP st.I (jQ (passedJ js pc.l)))
        (scaleP (-pr.u) (jD (passedJ js pc.l))))
      pr.A st.inter st.slope pr.err st.neg st.mom pc.A0 pc.A1 pc.B0 pc.B1 pr.C pr.u0 pr.u1 pr.u)
      (max pc.l pr.u) pc.h else true)

theorem pieceFastJ_ok {f : ℕ} {pr : Prof} {js : List (ℚ × ℚ)} (hsort : sortedPos pr.hs = true)
    {st : Agg} {P : List (ℚ × ℚ)} {pc : Piece} (hinv : st.Inv pr.A pr.B pr.hs P)
    (hP : ∀ p ∈ P, p.2 ≤ pc.l) (h : pieceFastJ f pr js st pc = true) :
    pieceOKJ f pr js pc = true ∧ pr.Q pc = st.Q ∧ pc.l < pc.h := by
  have h' := h
  simp only [pieceFastJ, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h'
  obtain ⟨hk, hhead, hlh, -⟩ := h'
  have hQ := future_ge hsort hinv (headGe_spec hhead)
  obtain ⟨hsplit, hlen, hI, hint, hsl, hneg, hmom⟩ := hinv
  have hPeq : pr.P pc = P := by
    simp only [Prof.P, hsplit, ← hk, hlen, List.take_left']
  have hQeq : pr.Q pc = st.Q := by
    simp only [Prof.Q, hsplit, ← hk, hlen, List.drop_left']
  refine ⟨?_, hQeq, hlh⟩
  have hPall : P.all (fun p => decide (p.2 ≤ pc.l)) = true := by
    rw [List.all_eq_true]; exact fun p hp => decide_eq_true (hP p hp)
  have hQall : (pr.Q pc).all (fun p => decide (pc.h ≤ p.2)) = true := by
    rw [hQeq, List.all_eq_true]; exact fun p hp => decide_eq_true (hQ p hp)
  have hIeq : pr.I pc = st.I := by rw [Prof.I, hPeq, hI]
  simp only [pieceFastJ, Bool.and_eq_true, and_assoc] at h
  obtain ⟨-, -, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
  simp only [pieceOKJ, hPall, hQall, hIeq, hPeq, ← hint, ← hsl, ← hneg, ← hmom, a1, a2, a3, a4,
    a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, Bool.and_self]

/-! ## Closed walks -/

def cellStepJ (g S0 err : ℚ) (hs js : List (ℚ × ℚ)) (σ : St) (s : ℚ) (σ' : St) (c : Cell) : Bool :=
  decide (c.l = s) && stepOK hs c.l σ σ' && cellFastJ g S0 err js (σ'.agg hs) c

def cellLastJ (g S0 err : ℚ) (hs js : List (ℚ × ℚ)) (σ : St) (s : ℚ) (σ' : St) (c : Cell) : Bool :=
  decide (c.l = s) && decide (c.h = 2) && stepOK hs c.l σ σ' && cellFastJ g S0 err js (σ'.agg hs) c

def pieceStepJ (f : ℕ) (pr : Prof) (js : List (ℚ × ℚ)) (σ : St) (s : ℚ) (σ' : St) (pc : Piece) :
    Bool :=
  decide (pc.l = s) && stepOK pr.hs pc.l σ σ' && pieceFastJ f pr js (σ'.agg pr.hs) pc

def pieceLastJ (f : ℕ) (pr : Prof) (js : List (ℚ × ℚ)) (σ : St) (s : ℚ) (σ' : St) (pc : Piece) :
    Bool :=
  decide (pc.l = s) && decide (pc.h = 2) && decide (σ'.k = pr.hs.length) &&
    stepOK pr.hs pc.l σ σ' && pieceFastJ f pr js (σ'.agg pr.hs) pc

theorem cellsStJ_sound {g S0 A B err : ℚ} {hs js : List (ℚ × ℚ)} (hsort : sortedPos hs = true) :
    ∀ (cs : List Cell) (ss : List St) (σ : St) (s : ℚ), σ.Rep A B (hs.take σ.k) →
      (∀ p ∈ hs.take σ.k, p.2 ≤ s) →
      closedSt (cellStepJ g S0 err hs js) Cell.h (cellLastJ g S0 err hs js) σ s ss cs = true →
      cellsFrom (cellGoodJ g S0 A B err hs js) s cs = true
  | [], ss, σ, s, _, _, h => by rw [closedSt_nil_right] at h; exact absurd h (by simp)
  | [c], [], σ, s, _, _, h => by simp [closedSt] at h
  | [c], [σ'], σ, s, hσ, hP, h => by
    simp only [closedSt, cellLastJ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hh⟩, hst⟩, hc⟩ := h
    obtain ⟨hσ', hP', hk⟩ := stepOK_sound hσ (fun p hp => hl ▸ hP p hp) hst
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl, hh⟩, cellFastJ_good hsort (St.agg_inv hσ' hk) hP' hc⟩
  | [c], σ' :: σ'' :: ss, σ, s, _, _, h => by simp [closedSt] at h
  | c :: c' :: cs, [], σ, s, _, _, h => by simp [closedSt] at h
  | c :: c' :: cs, σ' :: ss, σ, s, hσ, hP, h => by
    simp only [closedSt, cellStepJ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hst⟩, hc⟩, hrest⟩ := h
    obtain ⟨hσ', hP', hk⟩ := stepOK_sound hσ (fun p hp => hl ▸ hP p hp) hst
    have hlt := cellFastJ_lt hc
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl, cellFastJ_good hsort (St.agg_inv hσ' hk) hP' hc⟩,
      cellsStJ_sound hsort (c' :: cs) ss σ' c.h hσ'
        (fun p hp => le_trans (hP' p hp) hlt.le) hrest⟩

theorem walkStJ_sound {f : ℕ} {pr : Prof} {js : List (ℚ × ℚ)} (hsort : sortedPos pr.hs = true) :
    ∀ (ps : List Piece) (ss : List St) (σ : St) (s : ℚ), σ.Rep pr.A pr.B (pr.hs.take σ.k) →
      (∀ p ∈ pr.hs.take σ.k, p.2 ≤ s) →
      closedSt (pieceStepJ f pr js) Piece.h (pieceLastJ f pr js) σ s ss ps = true →
      walkFromJ f pr js s ps = true
  | [], ss, σ, s, _, _, h => by rw [closedSt_nil_right] at h; exact absurd h (by simp)
  | [pc], [], σ, s, _, _, h => by simp [closedSt] at h
  | [pc], [σ'], σ, s, hσ, hP, h => by
    simp only [closedSt, pieceLastJ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hl, hh⟩, hlen⟩, hst⟩, hc⟩ := h
    obtain ⟨hσ', hP', hk⟩ := stepOK_sound hσ (fun p hp => hl ▸ hP p hp) hst
    obtain ⟨hok, hQ, -⟩ := pieceFastJ_ok hsort (St.agg_inv hσ' hk) hP' hc
    have hQe : (pr.Q pc).isEmpty = true := by
      rw [hQ]; simp [St.agg, hlen]
    simp only [walkFromJ, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hl, hh⟩, hQe⟩, hok⟩
  | [pc], σ' :: σ'' :: ss, σ, s, _, _, h => by simp [closedSt] at h
  | pc :: pc' :: ps, [], σ, s, _, _, h => by simp [closedSt] at h
  | pc :: pc' :: ps, σ' :: ss, σ, s, hσ, hP, h => by
    simp only [closedSt, pieceStepJ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hst⟩, hc⟩, hrest⟩ := h
    obtain ⟨hσ', hP', hk⟩ := stepOK_sound hσ (fun p hp => hl ▸ hP p hp) hst
    obtain ⟨hok, -, hlt⟩ := pieceFastJ_ok hsort (St.agg_inv hσ' hk) hP' hc
    simp only [walkFromJ, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl, hok⟩, walkStJ_sound hsort (pc' :: ps) ss σ' pc.h hσ'
      (fun p hp => le_trans (hP' p hp) hlt.le) hrest⟩

/-! ## Assembly -/

def certHeadJS (c : CertJ) : Bool :=
  certHeadJ c.toCert c.js && sortedPos c.hs && !c.js.isEmpty

def certCellsJ (c : CertJ) (ss : List St) : Bool :=
  closedSt (cellStepJ c.g c.S0 c.err c.hs c.js) Cell.h (cellLastJ c.g c.S0 c.err c.hs c.js)
    (St.init c.A c.B) 0 ss c.cells

def certWalkJ (c : CertJ) (ss : List St) : Bool :=
  closedSt (pieceStepJ c.fuel c.prof c.js) Piece.h (pieceLastJ c.fuel c.prof c.js)
    (St.init c.A c.B) 0 ss c.pieces

theorem certOKJ_of_parts {c : CertJ} {sc sw : List St} (h1 : certHeadJS c = true)
    (h2 : certCellsJ c sc = true) (h3 : certWalkJ c sw = true) : certOKJ c = true := by
  simp only [certHeadJS, Bool.and_eq_true, Bool.not_eq_true'] at h1
  obtain ⟨⟨hhead, hsort⟩, hne⟩ := h1
  have h0 : (St.init c.A c.B).Rep c.A c.B (c.hs.take (St.init c.A c.B).k) := by
    simpa [St.init] using St.rep_init c.A c.B
  have hc := cellsStJ_sound hsort c.cells sc _ 0 h0 (by simp [St.init]) h2
  have hw := walkStJ_sound (f := c.fuel) (pr := c.prof) (js := c.js) hsort c.pieces sw _ 0 h0
    (by simp [St.init]) h3
  have hne' : c.js.isEmpty = false := hne
  simp only [certOKJ, hne', hhead, hc, hw, Bool.and_self, Bool.false_eq_true, if_false]

theorem certOKJ_of_certOK {c : CertJ} (hj : c.js = []) (h : certOK c.toCert = true) :
    certOKJ c = true := by
  simp [certOKJ, hj, h]

/-! ## Chunks -/

def cellsWSJ (c : CertJ) (ss : List St) : WS Cell := ⟨St.init c.A c.B, 0, ss, c.cells⟩
def piecesWSJ (c : CertJ) (ss : List St) : WS Piece := ⟨St.init c.A c.B, 0, ss, c.pieces⟩

def cellChunkJ (c : CertJ) (ss : List St) (n k : ℕ) : Bool :=
  WS.chunk (cellStepJ c.g c.S0 c.err c.hs c.js) Cell.h n (WS.adv Cell.h (k * n) (cellsWSJ c ss))

def cellRestJ (c : CertJ) (ss : List St) (n k : ℕ) : Bool :=
  WS.closed (cellStepJ c.g c.S0 c.err c.hs c.js) Cell.h (cellLastJ c.g c.S0 c.err c.hs c.js)
    (WS.adv Cell.h (k * n) (cellsWSJ c ss))

def pieceChunkJ (c : CertJ) (ss : List St) (n k : ℕ) : Bool :=
  WS.chunk (pieceStepJ c.fuel c.prof c.js) Piece.h n (WS.adv Piece.h (k * n) (piecesWSJ c ss))

def pieceRestJ (c : CertJ) (ss : List St) (n k : ℕ) : Bool :=
  WS.closed (pieceStepJ c.fuel c.prof c.js) Piece.h (pieceLastJ c.fuel c.prof c.js)
    (WS.adv Piece.h (k * n) (piecesWSJ c ss))

theorem certCellsJ_of_chunks {c : CertJ} {ss : List St} (n m : ℕ)
    (hc : ∀ k < m, cellChunkJ c ss n k = true) (hr : cellRestJ c ss n m = true) :
    certCellsJ c ss = true := by
  have := WS.of_chunks (cellStepJ c.g c.S0 c.err c.hs c.js) Cell.h
    (cellLastJ c.g c.S0 c.err c.hs c.js) n m (cellsWSJ c ss)
    (fun k hk => by simpa only [cellChunkJ, WS.adv_iterate_eq] using hc k hk)
    (by simpa only [cellRestJ, WS.adv_iterate_eq] using hr)
  simpa [certCellsJ, WS.closed, cellsWSJ] using this

theorem certWalkJ_of_chunks {c : CertJ} {ss : List St} (n m : ℕ)
    (hc : ∀ k < m, pieceChunkJ c ss n k = true) (hr : pieceRestJ c ss n m = true) :
    certWalkJ c ss = true := by
  have := WS.of_chunks (pieceStepJ c.fuel c.prof c.js) Piece.h (pieceLastJ c.fuel c.prof c.js) n m
    (piecesWSJ c ss)
    (fun k hk => by simpa only [pieceChunkJ, WS.adv_iterate_eq] using hc k hk)
    (by simpa only [pieceRestJ, WS.adv_iterate_eq] using hr)
  simpa [certWalkJ, WS.closed, piecesWSJ] using this

end PoissonReserve.Paper1
