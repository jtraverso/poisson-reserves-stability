module

public import PoissonReserve.Paper1.WarmAdaptive
public import PoissonReserve.Paper1.WarmChunk

/-!
# `arecOK` from separate checks

`arecOK_of_parts` gives `arecOK` from the scalar header and record conditions (`arecRest`), the
bands (`arecBands`), and the cells and pieces of the profile certificate.  Each can be its own
declaration, which keeps the kernel cache of each small.
-/

@[expose] public section


namespace PoissonReserve.Paper1

def arecRest (A : ARec) : Bool :=
  certHead A.cert && cellsEq A.cert.cells (A.tcells.map TCell.c) &&
  decide (A.cert.g = 18351 / 200000) && decide (A.cert.S0 = 48) &&
  decide (A.cert.u0 = U0q) && decide (A.cert.u1 = U1q) &&
  A.tcells.all (fun tc => tcellOK A.base ⟨tc.c, tc.k, false⟩) &&
  A.cert.pieces.all (apieceOK A) &&
  A.tcells.all (fun tc => decide (tc.c.h ≤ A.L) || decide (A.L ≤ tc.c.l)) &&
  A.tcells.any (fun tc => decide (tc.c.h = A.L)) && decide (0 < A.L)

def arecBands (A : ARec) : Bool := A.bands.all (bandOK A)

theorem arecOK_of_parts {A : ARec} {sc sw : List St} (h1 : arecRest A = true)
    (h4 : arecBands A = true)
    (h2 : certCells A.cert sc = true) (h3 : certWalk A.cert sw = true) : arecOK A = true := by
  simp only [arecRest, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩ := h1
  have hc := certOK_of_parts hh h2 h3
  simp only [arecBands] at h4
  simp only [arecOK, hc, a2, a3, a4, a5, a6, a7, a8, h4, a9, a10, a11, Bool.and_self]

end PoissonReserve.Paper1
