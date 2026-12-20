module

public import PoissonReserve.Paper1.WarmVertex
public import PoissonReserve.Paper1.WarmChunkJ

/-!
# `vrecOK` from separate checks

Each vertex certificate is checked by `certOK_of_parts` (header, chunked cells, chunked walk),
its vertex conditions by `vertRest`, the record by `vrecRest` and the bands by `vrecBands`; each
is its own declaration.
-/

@[expose] public section


namespace PoissonReserve.Paper1

instance : Inhabited Cert := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, [], [], [], 0⟩⟩

def vertRest (V : VRec) (pt : ℚ × ℚ × ℚ × Bool) (c : CertJ) : Bool :=
  decide (c.g = 18351 / 200000) && decide (c.S0 = 48) && decide (c.u0 = U0q) &&
  decide (c.u1 = U1q) && decide (c.C = V.C) && shapeEq c.cells (V.cells.map VCell.c) &&
  (V.cells.zip c.cells).all (fun p => vcellOK pt p.1 p.2) && c.pieces.all (vpieceOK V pt.2.2.2)

theorem vertOK_of_parts {V : VRec} {pt : ℚ × ℚ × ℚ × Bool} {c : CertJ} (h0 : certOKJ c = true)
    (h1 : vertRest V pt c = true) : vertOK V pt c = true := by
  simp only [vertRest, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h1
  simp only [vertOK, h0, a1, a2, a3, a4, a5, a6, a7, a8, Bool.and_self]

def vrecRest (V : VRec) : Bool :=
  decide (V.certs.length = V.pts.length) &&
  decide (V.b0 ≤ V.b1) && decide (V.q0 ≤ V.q1) && decide (V.rlo ≤ V.rhi) &&
  sepPairs V.bands &&
  V.cells.all (fun vc => decide (vc.c.h ≤ V.L) || decide (V.L ≤ vc.c.l)) &&
  (V.bands.isEmpty || (decide (0 < V.L) && V.cells.any (fun vc => decide (vc.c.h = V.L))))

def vrecBands (V : VRec) : Bool := V.bands.all (vbandOK V)

theorem vrecOK_of_parts {V : VRec} (h1 : vrecRest V = true) (h2 : vrecBands V = true)
    (h3 : ∀ i < V.pts.length, vertOK V (V.pts[i]!) (V.certs[i]!) = true) : vrecOK V = true := by
  simp only [vrecRest, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h1
  have hall : (V.pts.zip V.certs).all (fun p => vertOK V p.1 p.2) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hi1 : i < V.pts.length := by simp at hi; omega
    have hi2 : i < V.certs.length := by simp at hi; omega
    have := h3 i hi1
    rw [getElem!_pos V.pts i hi1, getElem!_pos V.certs i hi2] at this
    simpa using this
  simp only [vrecBands] at h2
  simp only [vrecOK, a1, a2, a3, a4, a5, a6, a7, h2, hall, Bool.and_self]

/-- `vbandOK` without its segment and cell checks. -/
def vbandHead (V : VRec) (vb : VBand) : Bool :=
  let b := vb.b
  let rc := resConst b.sib
  b.ab.ok && vb.abh.ok && decide (b.ab.L = V.L) && decide (b.ab.v = 1 / 48) &&
  decide (b.ab.w0 = b.w0) && decide (b.ab.w1 = b.w1) &&
  decide (vb.abh.L = b.ab.L ∧ vb.abh.v = b.ab.v ∧ vb.abh.w0 = vb.w0h ∧ vb.abh.w1 = b.ab.w1 ∧
    vb.abh.H0 = b.ab.H0 ∧ vb.abh.Hc = b.ab.Hc ∧ vb.abh.e0 = b.ab.e0 ∧ vb.abh.ec = b.ab.ec) &&
  decide (1 / 4 ≤ b.lo) && decide (b.lo < b.Tc) && decide (b.Tc ≤ 2) && decide (V.L < b.lo) &&
  decide (0 ≤ b.wp) && decide (0 ≤ vb.w0h - (b.w1 + b.wp) * V.L) && decide (vb.w0h ≤ b.w0) &&
  decide (vb.w0h ≤ rc.1 + rc.2.1 * V.b0 - rc.2.2.1 * V.rhi) &&
  decide (b.w0 ≤ rc.1 + rc.2.1 * V.b0 - rc.2.2.1 * V.rlo) &&
  (V.jr || decide (b.w0 = vb.w0h)) &&
  decide (rc.2.2.2.1 ≤ b.w1) && decide (rc.2.2.2.2 ≤ b.wp) &&
  decide (1 < b.kk * 48)

def vbandSegs (V : VRec) (vb : VBand) : Bool := vb.b.segs.all (segOK vb.b V.L)

def vbandCells (V : VRec) (vb : VBand) : Bool :=
  V.cells.all (fun vc => !decide (vc.c.h ≤ V.L) || vecellOK vb vc)

theorem vbandOK_of_parts {V : VRec} {vb : VBand} (h1 : vbandHead V vb = true)
    (h2 : vbandSegs V vb = true) (h3 : vbandCells V vb = true) : vbandOK V vb = true := by
  simp only [vbandHead] at h1
  simp only [vbandSegs] at h2
  simp only [vbandCells] at h3
  simp only [vbandOK, h1, h2, h3, Bool.and_self]

end PoissonReserve.Paper1
