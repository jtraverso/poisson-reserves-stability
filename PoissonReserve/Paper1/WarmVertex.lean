module

public import PoissonReserve.Paper1.WarmAdaptive
public import PoissonReserve.Paper1.VertexCertJ

/-!
# Vertex records of the warm window (coupled reader, 091755)

A vertex record certifies a density box `[b₀,b₁] × [q₀,q₁]` and a rank interval `[r_lo, r_hi]`
with one profile certificate per vertex.  The price line of a cell is affine in the densities
and the rank, `I(b,q,r) = d + 2w - w r + 2 q_h q + v_B b`; at the network's point it is the
convex combination of its vertex values with the product weights of the point.  Each vertex
certificate has its own intercepts `α_v` (checked against `I` at the vertex) and its own profile;
the cells, the tangent references and the slopes are common (`VertexCert`).

Without joint rank the four vertices sit at `r_lo` (the line decreases with the rank).  With
joint rank there are eight: four at `r_lo` with the reserve `w₀^lo` and four at `r_hi` with
`w₀^hi`; the reader is common and the reserve of the network, `w₀(r)`, interpolates both, so the
bonus `α` (linear in `w₀`) interpolates the two sides as the vertex weights do.

`vrec_record` gives the obligation of `WarmObligation` on the box.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

/-- A cell: geometry with the largest vertex intercept `c.α`, price row, least vertex intercept. -/
structure VCell where
  (c : Cell) (k : ℕ) (alo : ℚ)

instance : Inhabited VCell := ⟨⟨default, 0, 0⟩⟩

/-- A band: the reader and the side of `r_lo` (`b`, reserve `b.w0`, bonus `b.ab`), and the side of
`r_hi` (reserve `w0h`, bonus `abh`). -/
structure VBand where
  (b : ABand) (w0h : ℚ) (abh : ABonus)

structure VRec where
  (certs : List CertJ)
  (cells : List VCell)
  (b0 b1 q0 q1 rlo rhi : ℚ)
  (jr : Bool)
  (L C : ℚ)
  (bands : List VBand)

/-- Intercept of a price line at a point. -/
def vI (np : NP) (b q r : ℚ) : ℚ := np.d + 2 * np.w - np.w * r + 2 * np.qh * q + np.vB * b

/-- The vertices `(b, q, r, side)`; `side = true`: the reserve of `r_hi`. -/
def corners4 (V : VRec) (r : ℚ) (side : Bool) : List (ℚ × ℚ × ℚ × Bool) :=
  [(V.b0, V.q0, r, side), (V.b0, V.q1, r, side), (V.b1, V.q0, r, side), (V.b1, V.q1, r, side)]

def VRec.pts (V : VRec) : List (ℚ × ℚ × ℚ × Bool) :=
  if V.jr then corners4 V V.rlo false ++ corners4 V V.rhi true else corners4 V V.rlo true

/-- Bonus coefficients of a side. -/
def VBand.coef (vb : VBand) (side : Bool) : ℚ × ℚ × ℚ × ℚ :=
  if side then (vb.abh.A0, vb.abh.A1, vb.abh.B0, vb.abh.B1)
  else (vb.b.ab.A0, vb.b.ab.A1, vb.b.ab.B0, vb.b.ab.B1)

def vbandPiece (vb : VBand) (side : Bool) (pc : Piece) : Bool :=
  decide (vb.b.lo ≤ pc.l ∧ pc.h ≤ vb.b.Tc ∧ pc.A0 = (vb.coef side).1 ∧ pc.A1 = (vb.coef side).2.1 ∧
    pc.B0 = (vb.coef side).2.2.1 ∧ pc.B1 = (vb.coef side).2.2.2)

def vpieceOK (V : VRec) (side : Bool) (pc : Piece) : Bool :=
  zeroBonus pc || V.bands.any (fun vb => vbandPiece vb side pc)

/-- The vertex test of a cell. -/
def vcellOK (pt : ℚ × ℚ × ℚ × Bool) (vc : VCell) (c' : Cell) : Bool :=
  match normPriceAt vc.k with
  | none => false
  | some np =>
    let I := vI np pt.1 pt.2.1 pt.2.2.1
    decide (0 ≤ np.w) && decide (0 ≤ np.t) &&
    decide (I + (np.u - np.w) * vc.c.l ≤ c'.α + vc.c.β * vc.c.l) &&
    decide (I + (np.u - np.w) * vc.c.h ≤ c'.α + vc.c.β * vc.c.h) &&
    decide (vc.alo ≤ c'.α) && decide (c'.α ≤ vc.c.α)

/-- The certificate of one vertex. -/
def vertOK (V : VRec) (pt : ℚ × ℚ × ℚ × Bool) (c : CertJ) : Bool :=
  certOKJ c && decide (c.g = 18351 / 200000) && decide (c.S0 = 48) && decide (c.u0 = U0q) &&
  decide (c.u1 = U1q) && decide (c.C = V.C) && shapeEq c.cells (V.cells.map VCell.c) &&
  (V.cells.zip c.cells).all (fun p => vcellOK pt p.1 p.2) && c.pieces.all (vpieceOK V pt.2.2.2)

/-- An early cell of a band: a segment of the reader carries it. -/
def vecellSeg (vb : VBand) (t : ℚ) (vc : VCell) (sg : ASeg) : Bool :=
  let c := vc.c
  decide (sg.l ≤ c.l) && decide (sg.τ ≤ t) &&
  decide (sg.k ≤ vc.alo + c.β * c.l) && decide (sg.k ≤ vc.alo + c.β * c.h) &&
  decide (c.α + c.β * c.l ≤ sg.u) && decide (c.α + c.β * c.h ≤ sg.u) &&
  decide (vb.b.kk ≤ vc.alo + (c.β - sg.τ) * c.l) && decide (vb.b.kk ≤ vc.alo + (c.β - sg.τ) * c.h) &&
  (!sg.jt || decide (sg.Bm ≤ vb.w0h - vb.b.w1 * c.h))

def vecellOK (vb : VBand) (vc : VCell) : Bool :=
  match normPriceAt vc.k with
  | none => false
  | some np => vb.b.segs.any (vecellSeg vb np.t vc)

def vbandOK (V : VRec) (vb : VBand) : Bool :=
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
  decide (1 < b.kk * 48) && b.segs.all (segOK b V.L) &&
  V.cells.all (fun vc => !decide (vc.c.h ≤ V.L) || vecellOK vb vc)

/-- The bonus of a side at `(t, x)`. -/
def bonQ (vb : VBand) (side : Bool) (t x : ℚ) : ℚ :=
  ((vb.coef side).1 * t - (vb.coef side).2.1) + x * ((vb.coef side).2.2.2 - (vb.coef side).2.2.1 * t)

/-- Two bands, as half-open intervals `[lo, Tc)`, are disjoint. -/
def bandSep (vb vb' : VBand) : Bool := decide (vb.b.Tc ≤ vb'.b.lo) || decide (vb'.b.Tc ≤ vb.b.lo)

def sepPairs : List VBand → Bool
  | [] => true
  | vb :: rest => rest.all (bandSep vb) && sepPairs rest

def vrecOK (V : VRec) : Bool :=
  decide (V.certs.length = V.pts.length) && (V.pts.zip V.certs).all (fun p => vertOK V p.1 p.2) &&
  decide (V.b0 ≤ V.b1) && decide (V.q0 ≤ V.q1) && decide (V.rlo ≤ V.rhi) &&
  V.bands.all (vbandOK V) && sepPairs V.bands &&
  V.cells.all (fun vc => decide (vc.c.h ≤ V.L) || decide (V.L ≤ vc.c.l)) &&
  (V.bands.isEmpty || (decide (0 < V.L) && V.cells.any (fun vc => decide (vc.c.h = V.L))))

/-! ## Facts -/

theorem vbandOK_facts {V : VRec} {vb : VBand} (h : vbandOK V vb = true) :
    vb.b.ab.ok = true ∧ vb.abh.ok = true ∧ vb.b.ab.L = V.L ∧ vb.b.ab.v = 1 / 48 ∧
    vb.b.ab.w0 = vb.b.w0 ∧ vb.b.ab.w1 = vb.b.w1 ∧
    (vb.abh.L = vb.b.ab.L ∧ vb.abh.v = vb.b.ab.v ∧ vb.abh.w0 = vb.w0h ∧ vb.abh.w1 = vb.b.ab.w1 ∧
      vb.abh.H0 = vb.b.ab.H0 ∧ vb.abh.Hc = vb.b.ab.Hc ∧ vb.abh.e0 = vb.b.ab.e0 ∧
      vb.abh.ec = vb.b.ab.ec) ∧
    1 / 4 ≤ vb.b.lo ∧ vb.b.lo < vb.b.Tc ∧ vb.b.Tc ≤ 2 ∧ V.L < vb.b.lo ∧ 0 ≤ vb.b.wp ∧
    0 ≤ vb.w0h - (vb.b.w1 + vb.b.wp) * V.L ∧ vb.w0h ≤ vb.b.w0 ∧
    vb.w0h ≤ (resConst vb.b.sib).1 + (resConst vb.b.sib).2.1 * V.b0 -
      (resConst vb.b.sib).2.2.1 * V.rhi ∧
    vb.b.w0 ≤ (resConst vb.b.sib).1 + (resConst vb.b.sib).2.1 * V.b0 -
      (resConst vb.b.sib).2.2.1 * V.rlo ∧
    (V.jr = true ∨ vb.b.w0 = vb.w0h) ∧
    (resConst vb.b.sib).2.2.2.1 ≤ vb.b.w1 ∧ (resConst vb.b.sib).2.2.2.2 ≤ vb.b.wp ∧
    1 < vb.b.kk * 48 ∧ (∀ sg ∈ vb.b.segs, segOK vb.b V.L sg = true) ∧
    (∀ vc ∈ V.cells, vc.c.h ≤ V.L → vecellOK vb vc = true) := by
  unfold vbandOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, fun vc hvc hh => ?_⟩
  rcases h22 vc hvc with h | h
  · exact absurd hh h
  · exact h

theorem vecellOK_facts {vb : VBand} {vc : VCell} (h : vecellOK vb vc = true) :
    ∃ q, Prices.linesOne[vc.k]? = some q ∧ ∃ sg ∈ vb.b.segs, sg.l ≤ vc.c.l ∧ sg.τ ≤ (normP q).t ∧
      sg.k ≤ vc.alo + vc.c.β * vc.c.l ∧ sg.k ≤ vc.alo + vc.c.β * vc.c.h ∧
      vc.c.α + vc.c.β * vc.c.l ≤ sg.u ∧ vc.c.α + vc.c.β * vc.c.h ≤ sg.u ∧
      vb.b.kk ≤ vc.alo + (vc.c.β - sg.τ) * vc.c.l ∧ vb.b.kk ≤ vc.alo + (vc.c.β - sg.τ) * vc.c.h ∧
      (sg.jt = true → sg.Bm ≤ vb.w0h - vb.b.w1 * vc.c.h) := by
  unfold vecellOK at h
  rw [normPriceAt_match] at h
  split at h
  · simp at h
  · rename_i q hq
    refine ⟨q, hq, ?_⟩
    obtain ⟨sg, hsg, h⟩ := List.any_eq_true.1 h
    simp only [vecellSeg, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    refine ⟨sg, hsg, h1, h2, h3, h4, h5, h6, h7, h8, fun hjt => ?_⟩
    rcases h9 with h | h
    · simp [hjt] at h
    · exact h

theorem vcellOK_facts {pt : ℚ × ℚ × ℚ × Bool} {vc : VCell} {c' : Cell}
    (h : vcellOK pt vc c' = true) :
    ∃ q, Prices.linesOne[vc.k]? = some q ∧ 0 ≤ (normP q).w ∧ 0 ≤ (normP q).t ∧
      vI (normP q) pt.1 pt.2.1 pt.2.2.1 + ((normP q).u - (normP q).w) * vc.c.l ≤
        c'.α + vc.c.β * vc.c.l ∧
      vI (normP q) pt.1 pt.2.1 pt.2.2.1 + ((normP q).u - (normP q).w) * vc.c.h ≤
        c'.α + vc.c.β * vc.c.h ∧
      vc.alo ≤ c'.α ∧ c'.α ≤ vc.c.α := by
  unfold vcellOK at h
  rw [normPriceAt_match] at h
  split at h
  · simp at h
  · rename_i q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨q, hq, h0, h1, h2, h3, h4, h5⟩

theorem vertOK_facts {V : VRec} {pt : ℚ × ℚ × ℚ × Bool} {c : CertJ} (h : vertOK V pt c = true) :
    certOKJ c = true ∧ c.g = 18351 / 200000 ∧ c.S0 = 48 ∧ c.u0 = U0q ∧ c.u1 = U1q ∧ c.C = V.C ∧
    shapeEq c.cells (V.cells.map VCell.c) = true ∧
    (∀ p ∈ V.cells.zip c.cells, vcellOK pt p.1 p.2 = true) ∧
    (∀ pc ∈ c.pieces, vpieceOK V pt.2.2.2 pc = true) := by
  simp only [vertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem vrecOK_facts {V : VRec} (h : vrecOK V = true) :
    V.certs.length = V.pts.length ∧ (∀ p ∈ V.pts.zip V.certs, vertOK V p.1 p.2 = true) ∧
    V.b0 ≤ V.b1 ∧ V.q0 ≤ V.q1 ∧ V.rlo ≤ V.rhi ∧ (∀ vb ∈ V.bands, vbandOK V vb = true) ∧
    sepPairs V.bands = true ∧ (∀ vc ∈ V.cells, vc.c.h ≤ V.L ∨ V.L ≤ vc.c.l) ∧
    (V.bands = [] ∨ (0 < V.L ∧ ∃ vc ∈ V.cells, vc.c.h = V.L)) := by
  simp only [vrecOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.isEmpty_iff, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem sepPairs_mem : ∀ {l : List VBand}, sepPairs l = true → ∀ x ∈ l, ∀ y ∈ l,
    x = y ∨ bandSep x y = true ∨ bandSep y x = true
  | [], _, x, hx, _, _ => absurd hx (by simp)
  | vb :: rest, h, x, hx, y, hy => by
    simp only [sepPairs, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx'
    · rcases List.mem_cons.1 hy with rfl | hy'
      · left; rfl
      · right; left; exact h1 y hy'
    · rcases List.mem_cons.1 hy with rfl | hy'
      · right; right; exact h1 x hx'
      · exact sepPairs_mem h2 x hx' y hy'

/-! ## The scalar inequality with vertex certificates -/

theorem cert_scalar_vertices (cs : List WVJ) (cells0 : List Cell) (C : ℚ)
    (hok : ∀ p ∈ cs, certOKJ p.2.1 = true ∧ 0 ≤ p.1 ∧ p.2.1.g = 18351 / 200000 ∧ p.2.1.S0 = 48 ∧
      p.2.1.C = C ∧ p.2.1.u0 = U0q ∧ p.2.1.u1 = U1q ∧ shapeEq p.2.1.cells cells0 = true)
    (hw1 : (cs.map fun p => p.1).sum = 1)
    (s : ℝ) (hs48 : 48 ≤ s) (d j : ℕ) (hds : 7 * s ≤ 2 * d + 2) (hj : 2 ≤ j)
    (hjs : (j : ℝ) ≤ 2 * s) (K : ℕ → ℝ)
    (hK : ∀ a < j - 1, 1 ≤ K a ∧ ∃ i < cells0.length, ((cells0[i]!).l : ℝ) ≤ a / s ∧
      (∀ p ∈ cs, InCell p.2.1.js (cells0[i]!).h ((a : ℝ) / s)) ∧
      K a ≤ s * (cs.map fun p => p.1 * (((p.2.1.cells[i]!).α : ℝ) +
        (cells0[i]!).β * ((a : ℝ) / s))).sum)
    (hbonus : ∀ p ∈ cs, ∀ pc ∈ p.2.1.pieces, (pc.l : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / s →
      ((j - 1 : ℕ) : ℝ) / s ≤ pc.h → (((j - 1 : ℕ) : ℝ) / s < pc.h ∨ pc.h = 2) →
      ((pc.A0 : ℝ) * (((j - 1 : ℕ) : ℝ) / s) - pc.A1) +
        (1 / s) * (pc.B1 - pc.B0 * (((j - 1 : ℕ) : ℝ) / s)) ≤ p.2.2 * (1 / s)) :
    ((1 - bankLoss d j) ^ j)⁻¹ *
        (uniformProduct K j 0 * Real.exp (-(cs.map fun p => p.1 * p.2.2).sum)) ≤
      degreeProfile (paper1Target / s) j := by
  have hj1 : 1 ≤ j - 1 := by omega
  have hjn : j - 1 + 1 = j := by omega
  have hnR : ((j - 1 : ℕ) : ℝ) + 1 ≤ 2 * s := by
    have h1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hjn
    rw [h1]; exact hjs
  have hbl := bankLoss_reader 48 s d j (by norm_num) hs48 hds (by omega)
  simp only at hbl
  have hblank : 0 ≤ bankLoss d j := by
    unfold bankLoss
    have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hd : (0 : ℝ) < d := by linarith
    have : 0 ≤ 115 / 72 * ((j : ℝ) - 1) + 10 / 9 := by nlinarith
    positivity
  have hcast : (((j - 1 : ℕ) : ℝ)) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hA : bankLoss d j ≤ (1 / s) ^ 2 *
      (((U0q : ℚ) : ℝ) + ((U1q : ℚ) : ℝ) * (((j - 1 : ℕ) : ℝ) / s)) := by
    rw [hcast]
    have e0 : ((U0q : ℚ) : ℝ) = (197 / 528) / ((7 * 48 - 2) / (2 * 48)) ^ 2 +
        (10 / 9) / (48 * ((7 * 48 - 2) / (2 * 48)) ^ 3) := by
      simp only [U0q]; push_cast; norm_num
    have e1 : ((U1q : ℚ) : ℝ) = (115 / 72) / ((7 * 48 - 2) / (2 * 48)) ^ 3 := by
      simp only [U1q]; push_cast; norm_num
    rw [e0, e1]; linarith
  have hsound := cert_sound_verticesJ cs cells0 (18351 / 200000) 48 C U0q U1q hok hw1 s
    (by push_cast; linarith) (j - 1) hj1 hnR K hK hbonus (bankLoss d j) hblank hA
  have hg' : (((18351 / 200000 : ℚ) : ℝ)) = paper1Target := by
    simp only [paper1Target]; push_cast; norm_num
  rw [hjn, hg'] at hsound
  exact hsound

/-! ## The point of the network among the vertices -/

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- The line value at the exact point of the network. -/
theorem lineValue_le_point (net : RedirectionIncidence E B) (π : PriceR ℝ) (A : Finset E)
    (hw : 0 ≤ π.w) (hs : 0 < (Fintype.card B : ℝ)) {r0 : ℝ} (hr : r0 ≤ rDen net) :
    lineValue net π A ≤ (Fintype.card B : ℝ) *
      ((π.d + 2 * π.w - π.w * r0 + 2 * π.qh * qDen net + π.vB * bDen net) +
        (π.u - π.w) * ((A.card : ℝ) / Fintype.card B)) -
      π.t * ((A ∩ privEdges net).card : ℝ) := by
  have hp : (A.filter fun e => net.requester e = none) = A ∩ privEdges net := by
    ext e; simp [privEdges]
  set s : ℝ := (Fintype.card B : ℝ) with hsdef
  have hQ : ((reciprocalBlocks net).card : ℝ) = s * (2 * qDen net) := by
    rw [qDen, ← hsdef]; field_simp
  have hB : ((branchBlocks net).card : ℝ) = s * bDen net := by
    rw [bDen, mul_div_cancel₀ _ hs.ne']
  have hE : (Fintype.card E : ℝ) ≤ s * (2 - r0) := by
    have : r0 * s ≤ 2 * s - Fintype.card E := by
      have := (le_div_iff₀ hs).1 hr; linarith
    nlinarith
  unfold lineValue
  rw [hQ, hB, hp]
  have hwE : π.w * (Fintype.card E : ℝ) ≤ π.w * (s * (2 - r0)) := mul_le_mul_of_nonneg_left hE hw
  have hua : s * ((π.u - π.w) * ((A.card : ℝ) / s)) = (π.u - π.w) * A.card := by
    rw [show s * ((π.u - π.w) * ((A.card : ℝ) / s)) = (π.u - π.w) * ((A.card : ℝ) / s * s) by ring,
      div_mul_cancel₀ _ hs.ne']
  nlinarith [hwE, hua]

/-- Interpolation parameter of `x` in `[x₀, x₁]`. -/
def mu (x0 x1 x : ℝ) : ℝ := if x0 < x1 then (x - x0) / (x1 - x0) else 0

theorem mu_facts {x0 x1 x : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) :
    0 ≤ mu x0 x1 x ∧ mu x0 x1 x ≤ 1 ∧ x = (1 - mu x0 x1 x) * x0 + mu x0 x1 x * x1 := by
  unfold mu
  split_ifs with h
  · have hd : 0 < x1 - x0 := by linarith
    refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith), ?_⟩
    field_simp; ring
  · have : x = x0 := by linarith
    simp [this]

def wts4 (f mb mq : ℝ) : List ℝ := [f * (1 - mb) * (1 - mq), f * (1 - mb) * mq, f * mb * (1 - mq), f * mb * mq]

/-- The weights of the vertices of `V.pts`. -/
def VRec.wts (V : VRec) (mb mq mr : ℝ) : List ℝ :=
  if V.jr then wts4 (1 - mr) mb mq ++ wts4 mr mb mq else wts4 1 mb mq

theorem VRec.wts_nonneg (V : VRec) {mb mq mr : ℝ} (hb0 : 0 ≤ mb) (hb1 : mb ≤ 1) (hq0 : 0 ≤ mq)
    (hq1 : mq ≤ 1) (hr0 : 0 ≤ mr) (hr1 : mr ≤ 1) : ∀ w ∈ V.wts mb mq mr, 0 ≤ w := by
  have a := sub_nonneg.2 hb1; have b := sub_nonneg.2 hq1; have c := sub_nonneg.2 hr1
  unfold VRec.wts wts4
  split_ifs <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] <;> rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> positivity

theorem VRec.wts_length (V : VRec) (mb mq mr : ℝ) : (V.wts mb mq mr).length = V.pts.length := by
  unfold VRec.wts VRec.pts; split_ifs <;> rfl

/-- The weighted sum of an affine function of the vertices. -/
theorem VRec.wts_sum (V : VRec) (mb mq mr c0 cb cq cr cs : ℝ) :
    (((V.wts mb mq mr).zip V.pts).map (fun y => y.1 * (c0 + cb * (y.2.1 : ℝ) + cq * (y.2.2.1 : ℝ) +
      cr * (y.2.2.2.1 : ℝ) + cs * (if y.2.2.2.2 then 1 else 0)))).sum =
      c0 + cb * ((1 - mb) * V.b0 + mb * V.b1) + cq * ((1 - mq) * V.q0 + mq * V.q1) +
        cr * (if V.jr then (1 - mr) * V.rlo + mr * V.rhi else (V.rlo : ℝ)) +
        cs * (if V.jr then mr else 1) := by
  unfold VRec.wts VRec.pts wts4 corners4
  cases V.jr <;> simp <;> ring

theorem zip_proj {α β γ : Type*} : ∀ (l : List α) (m : List β) (n : List γ), m.length = n.length →
    (l.zip (m.zip n)).map (fun x => (x.1, x.2.1)) = l.zip m
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | _ :: _, _ :: _, [], h => by simp at h
  | a :: l, b :: m, c :: n, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact zip_proj l m n (by simpa using h)

theorem mem_zip_getBang {α β : Type*} [Inhabited α] [Inhabited β] {l : List α} {m : List β} {i : ℕ}
    (hl : i < l.length) (hm : i < m.length) : (l[i]!, m[i]!) ∈ l.zip m := by
  rw [getElem!_pos l i hl, getElem!_pos m i hm, List.mem_iff_getElem]
  refine ⟨i, by simp [hl, hm], ?_⟩
  simp

theorem getBang_map {α β : Type*} [Inhabited α] [Inhabited β] (f : α → β) {l : List α} {i : ℕ}
    (h : i < l.length) : (l.map f)[i]! = f l[i]! := by
  rw [getElem!_pos l i h, getElem!_pos (l.map f) i (by simpa using h)]
  simp

/-- A convex combination of numbers above `c` is above `c`. -/
theorem convex_gt {ι : Type*} (l : List ι) (w x : ι → ℝ) (c : ℝ) (hw : ∀ p ∈ l, 0 ≤ w p)
    (hx : ∀ p ∈ l, c < x p) (h1 : (l.map w).sum = 1) : c < (l.map fun p => w p * x p).sum := by
  have hpos : ∃ p ∈ l, 0 < w p := by
    by_contra hne
    push_neg at hne
    have : (l.map w).sum ≤ (l.map fun _ => (0 : ℝ)).sum :=
      List.sum_le_sum (fun p hp => hne p hp)
    simp at this
    linarith
  obtain ⟨p, hp, hwp⟩ := hpos
  have e : (l.map fun p => w p * x p).sum - c = (l.map fun p => w p * (x p - c)).sum := by
    have key : ∀ l' : List ι, (l'.map fun p => w p * (x p - c)).sum =
        (l'.map fun p => w p * x p).sum - c * (l'.map w).sum := by
      intro l'; induction l' with
      | nil => simp
      | cons a l' ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [key, h1, mul_one]
  have hle : w p * (x p - c) ≤ (l.map fun p => w p * (x p - c)).sum :=
    List.single_le_sum (fun y hy => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      exact mul_nonneg (hw q hq) (sub_nonneg.2 (hx q hq).le)) _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  have := mul_pos hwp (sub_pos.2 (hx p hp))
  linarith

/-- A convex combination of numbers below (above) a bound. -/
theorem convex_le {ι : Type*} (l : List ι) (w x y : ι → ℝ) (hw : ∀ p ∈ l, 0 ≤ w p)
    (hxy : ∀ p ∈ l, x p ≤ y p) : (l.map fun p => w p * x p).sum ≤ (l.map fun p => w p * y p).sum :=
  List.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hxy p hp) (hw p hp))

theorem convex_const {ι : Type*} (l : List ι) (w : ι → ℝ) (c : ℝ) (h1 : (l.map w).sum = 1) :
    (l.map fun p => w p * c).sum = c := by
  rw [List.sum_map_mul_right, h1, one_mul]

/-! ## The reserve at a real floor -/

theorem reserve_gen (sib : Bool) (net : RedirectionIncidence E B)
    (hs : 0 < (Fintype.card B : ℝ)) (u : ℝ) (hu0 : 49 / 50 ≤ u) (hu1 : u ≤ 1) (S : Finset E)
    (κ : ℝ) (hκ : 0 < κ) (hcap : Capacity (topologyArray net (blockMu false net) u) S κ)
    (w0 w1 wp b0 rh : ℝ) (hb0 : b0 ≤ bDen net) (hrh : rDen net ≤ rh)
    (hw0 : w0 ≤ ((resConst sib).1 : ℝ) + ((resConst sib).2.1 : ℝ) * b0 - ((resConst sib).2.2.1 : ℝ) * rh)
    (hw1 : (((resConst sib).2.2.2.1 : ℚ) : ℝ) ≤ w1) (hwp : (((resConst sib).2.2.2.2 : ℚ) : ℝ) ≤ wp) :
    ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Sᶜ, (∑ f ∈ Sᶜ, condMatrix (topologyArray net (blockMu false net) u) S e f * v f) ≤
        privInd (privEdges net) e) ∧
      (w0 - w1 * S.card / Fintype.card B) * Fintype.card B -
        wp * (S ∩ privEdges net).card ≤ ∑ e ∈ Sᶜ, v e := by
  have hB : b0 * Fintype.card B ≤ (branchBlocks net).card := by
    have := (le_div_iff₀ hs).1 hb0; simpa [bDen] using this
  have hΔ : 2 * (Fintype.card B : ℝ) - Fintype.card E ≤ rh * Fintype.card B := by
    have := (div_le_iff₀ hs).1 hrh; simpa [rDen] using this
  have ha : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ (S ∩ privEdges net).card := Nat.cast_nonneg _
  cases hsb : sib
  · obtain ⟨v, hv0, hvf, hvk⟩ := sibling_reserve0 net S hu0 hu1 κ hκ hcap
    refine ⟨v, hv0, hvf, ?_⟩
    simp only [hsb, resConst, Bool.false_eq_true, ite_false] at hw0 hw1 hwp
    push_cast at hw0 hw1 hwp
    simp only [resK, resKp] at hvk
    refine reserve_combine (C0 := 2 + 4 * (3/25) + 2 * (1488/14425)) (S8 := 0)
      (X := 7 + 34 * (3/25) + 23 * (1008/14725) + 35 * (1488/14425 - 1008/14725))
      (Y := 1 + 14 * (3/25) + 9 * (1008/14725) + 13 * (1488/14425 - 1008/14725))
      (Z := 2 - 4 * (3/25) - 2 * (1488/14425)) hs le_rfl (by norm_num) ha hp hB hΔ
      (by linarith) (by linarith) (by linarith) ?_
    linarith
  · obtain ⟨v, hv0, hvf, hvk⟩ := sibling_reserve net S hu0 hu1 κ hκ hcap
    refine ⟨v, hv0, hvf, ?_⟩
    simp only [hsb, resConst, ite_true] at hw0 hw1 hwp
    push_cast at hw0 hw1 hwp
    simp only [resK, resKp, resSig] at hvk
    refine reserve_combine (C0 := 2 + 4 * (3/25) + 2 * (1488/14425) - 2 * (18600/319081))
      (S8 := 8 * (18600/319081))
      (X := 7 + 34 * (3/25) + 23 * (1008/14725) + 35 * (1488/14425 - 1008/14725) +
        47 * (18600/319081))
      (Y := 1 + 14 * (3/25) + 9 * (1008/14725) + 13 * (1488/14425 - 1008/14725) +
        17 * (18600/319081))
      (Z := 2 - 4 * (3/25) - 2 * (1488/14425) - 6 * (18600/319081)) hs (by norm_num)
      (by norm_num) ha hp hB hΔ (by linarith) (by linarith) (by linarith) ?_
    linarith

theorem resConst_X_nonneg (sib : Bool) : (0 : ℝ) ≤ (((resConst sib).2.2.1 : ℚ) : ℝ) := by
  have : (0 : ℚ) ≤ (resConst sib).2.2.1 := by cases sib <;> simp [resConst] <;> norm_num
  exact_mod_cast this

/-! ## The dominant band at a time -/

def bonR' (vb : VBand) (side : Bool) (t x : ℝ) : ℝ :=
  (((vb.coef side).1 : ℝ) * t - (vb.coef side).2.1) + x * (((vb.coef side).2.2.2 : ℝ) -
    (vb.coef side).2.2.1 * t)

/-- A band is active at `t`: `t ∈ [lo, Tc)`, or `t ∈ [lo, 2]` for the last band. -/
def Act (t : ℝ) (vb : VBand) : Prop :=
  (vb.b.lo : ℝ) ≤ t ∧ t ≤ vb.b.Tc ∧ (t < vb.b.Tc ∨ vb.b.Tc = 2)

/-- At most one band is active. -/
theorem act_unique {bands : List VBand} (hsep : sepPairs bands = true)
    (hlt : ∀ vb ∈ bands, vb.b.lo < vb.b.Tc ∧ vb.b.Tc ≤ 2) {t : ℝ} {a b : VBand} (ha : a ∈ bands)
    (hb : b ∈ bands) (hA : Act t a) (hB : Act t b) : a = b := by
  by_contra hab
  have one : ∀ {a b : VBand}, a ∈ bands → b ∈ bands → Act t a → Act t b →
      bandSep a b = true → False := by
    intro a b ha hb hA hB h
    obtain ⟨a0, a1, a2⟩ := hA
    obtain ⟨b0, b1, b2⟩ := hB
    have la := hlt a ha; have lb := hlt b hb
    have lb' : (b.b.lo : ℝ) < b.b.Tc := by exact_mod_cast lb.1
    have lb2 : (b.b.Tc : ℝ) ≤ 2 := by exact_mod_cast lb.2
    have la' : (a.b.lo : ℝ) < a.b.Tc := by exact_mod_cast la.1
    have la2 : (a.b.Tc : ℝ) ≤ 2 := by exact_mod_cast la.2
    simp only [bandSep, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have h' : (a.b.Tc : ℝ) ≤ b.b.lo := by exact_mod_cast h
      rcases a2 with a2 | a2
      · linarith
      · have : (a.b.Tc : ℝ) = 2 := by exact_mod_cast a2
        linarith
    · have h' : (b.b.Tc : ℝ) ≤ a.b.lo := by exact_mod_cast h
      rcases b2 with b2 | b2
      · linarith
      · have : (b.b.Tc : ℝ) = 2 := by exact_mod_cast b2
        linarith
  rcases sepPairs_mem hsep a ha b hb with h | h | h
  · exact hab h
  · exact one ha hb hA hB h
  · exact one hb ha hB hA h

/-! ## Cells and vertex sums -/

theorem vrec_cert0 {V : VRec} (hV : vrecOK V = true) : ∃ c ∈ V.certs, True := by
  obtain ⟨hlen, -⟩ := vrecOK_facts hV
  rcases h : V.certs with _ | ⟨c, _⟩
  · rw [h] at hlen
    unfold VRec.pts corners4 at hlen
    split_ifs at hlen <;> simp at hlen
  · exact ⟨c, by simp, trivial⟩

theorem vrec_vert {V : VRec} (hV : vrecOK V = true) {c : CertJ} (hc : c ∈ V.certs) :
    ∃ pt, (pt, c) ∈ V.pts.zip V.certs := by
  obtain ⟨hlen, -⟩ := vrecOK_facts hV
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  refine ⟨V.pts[i]'(by omega), ?_⟩
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp; omega, by simp⟩

/-- The facts of a vertex at a cell. -/
theorem vert_cell {V : VRec} (hV : vrecOK V = true) {pt : ℚ × ℚ × ℚ × Bool} {c : CertJ}
    (h : (pt, c) ∈ V.pts.zip V.certs) {i : ℕ} (hi : i < V.cells.length) :
    ∃ q, Prices.linesOne[(V.cells[i]!).k]? = some q ∧ 0 ≤ (normP q).w ∧ 0 ≤ (normP q).t ∧
      vI (normP q) pt.1 pt.2.1 pt.2.2.1 + ((normP q).u - (normP q).w) * (V.cells[i]!).c.l ≤
        (c.cells[i]!).α + (V.cells[i]!).c.β * (V.cells[i]!).c.l ∧
      vI (normP q) pt.1 pt.2.1 pt.2.2.1 + ((normP q).u - (normP q).w) * (V.cells[i]!).c.h ≤
        (c.cells[i]!).α + (V.cells[i]!).c.β * (V.cells[i]!).c.h ∧
      (V.cells[i]!).alo ≤ (c.cells[i]!).α ∧ (c.cells[i]!).α ≤ (V.cells[i]!).c.α ∧
      cellGoodJ c.g c.S0 c.A c.B c.err c.hs c.js (c.cells[i]!) = true ∧
      (c.cells[i]!).l = (V.cells[i]!).c.l ∧ (c.cells[i]!).h = (V.cells[i]!).c.h ∧
      (c.cells[i]!).β = (V.cells[i]!).c.β ∧ c.g = 18351 / 200000 ∧ c.S0 = 48 := by
  obtain ⟨-, hpts, -⟩ := vrecOK_facts hV
  obtain ⟨hcert, hg, hS0, -, -, -, hsh, hcells, -⟩ := vertOK_facts (hpts _ h)
  obtain ⟨hlen, hget⟩ := shapeEq_facts hsh
  have hi' : i < c.cells.length := by rw [hlen]; simpa using hi
  obtain ⟨e1, e2, -, e4⟩ := hget i hi'
  rw [getBang_map _ hi] at e1 e2 e4
  have hmem := mem_zip_getBang hi hi'
  obtain ⟨q, hq, hw, ht, h1, h2, h3, h4⟩ := vcellOK_facts (hcells _ hmem)
  have hcf := certOKJ_cells hcert
  exact ⟨q, hq, hw, ht, h1, h2, h3, h4, cellsFrom_mem_ok _ c.cells 0 hcf _ (getBang_mem hi'),
    e1, e2, e4, hg, hS0⟩

/-- The cells cover `[0,2)` half-open; below `L`, by cells ending before `L` when there are bands. -/
theorem vrec_cells {V : VRec} (hV : vrecOK V = true) (z : ℝ) (hz0 : 0 ≤ z) (hz2 : z < 2) :
    ∃ i < V.cells.length, ((V.cells[i]!).c.l : ℝ) ≤ z ∧ z ≤ (V.cells[i]!).c.h ∧
      (∀ c ∈ V.certs, InCell c.js (V.cells[i]!).c.h z) ∧
      (z < V.L → (V.cells[i]!).c.h ≤ V.L) := by
  obtain ⟨-, -, -, -, -, -, -, hsplit, -⟩ := vrecOK_facts hV
  obtain ⟨c, hc, -⟩ := vrec_cert0 hV
  obtain ⟨pt, hpt⟩ := vrec_vert hV hc
  obtain ⟨-, hpts, -⟩ := vrecOK_facts hV
  obtain ⟨hcert, -, -, -, -, -, hsh, -⟩ := vertOK_facts (hpts _ hpt)
  obtain ⟨hlen, -⟩ := shapeEq_facts hsh
  have hcf := certOKJ_cells hcert
  obtain ⟨cl, hcl, -, h1, h2⟩ := cellsFrom_cover_lt _ (fun c h => cellGoodJ_lt h) c.cells 0 hcf z
    (by simpa using hz0) hz2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hcl
  have hiV : i < V.cells.length := by rw [hlen] at hi; simpa using hi
  obtain ⟨-, -, -, -, -, -, -, -, -, e1, e2, -⟩ := vert_cell hV hpt hiV
  rw [getElem!_pos c.cells i hi] at e1 e2
  have h1' : ((V.cells[i]!).c.l : ℝ) ≤ z := by rw [← e1]; exact h1
  have h2' : z < ((V.cells[i]!).c.h : ℝ) := by rw [← e2]; exact h2
  have hmem : V.cells[i]! ∈ V.cells := by rw [getElem!_pos V.cells i hiV]; exact List.getElem_mem hiV
  refine ⟨i, hiV, h1', h2'.le, fun _ _ => InCell.of_lt h2', fun hzL => ?_⟩
  rcases hsplit _ hmem with hh | hl
  · exact_mod_cast hh
  · have : (V.L : ℝ) ≤ z := (by exact_mod_cast hl : (V.L : ℝ) ≤ _).trans h1'
    linarith

def VRec.Z (V : VRec) (mb mq mr : ℝ) : List (ℝ × (ℚ × ℚ × ℚ × Bool) × CertJ) :=
  (V.wts mb mq mr).zip (V.pts.zip V.certs)

/-- The cell `i` of the vertex mixture at `z`. -/
def VRec.Kz (V : VRec) (mb mq mr : ℝ) (i : ℕ) (z : ℝ) : ℝ :=
  ((V.Z mb mq mr).map fun x => x.1 * (((x.2.2.cells[i]!).α : ℝ) +
    ((V.cells.map VCell.c)[i]!).β * z)).sum

section Mix
variable {V : VRec} (hV : vrecOK V = true) {mb mq mr : ℝ} (hb0 : 0 ≤ mb) (hb1 : mb ≤ 1)
  (hq0 : 0 ≤ mq) (hq1 : mq ≤ 1) (hr0 : 0 ≤ mr) (hr1 : mr ≤ 1)
include hV hb0 hb1 hq0 hq1 hr0 hr1

theorem Z_mem {x : ℝ × (ℚ × ℚ × ℚ × Bool) × CertJ} (hx : x ∈ V.Z mb mq mr) :
    0 ≤ x.1 ∧ (x.2.1, x.2.2) ∈ V.pts.zip V.certs := by
  have h := List.of_mem_zip (show (x.1, x.2) ∈ (V.wts mb mq mr).zip (V.pts.zip V.certs) from hx)
  exact ⟨V.wts_nonneg hb0 hb1 hq0 hq1 hr0 hr1 _ h.1, h.2⟩

omit hb0 hb1 hq0 hq1 hr0 hr1 in
theorem Z_proj (f : ℚ × ℚ × ℚ × Bool → ℝ) :
    ((V.Z mb mq mr).map fun x => x.1 * f x.2.1) =
      ((V.wts mb mq mr).zip V.pts).map fun y => y.1 * f y.2 := by
  obtain ⟨hlen, -⟩ := vrecOK_facts hV
  rw [← zip_proj (V.wts mb mq mr) V.pts V.certs hlen.symm, List.map_map]
  rfl

omit hb0 hb1 hq0 hq1 hr0 hr1 in
theorem Z_w1 : ((V.Z mb mq mr).map fun x => x.1).sum = 1 := by
  have h := Z_proj hV (mb := mb) (mq := mq) (mr := mr) (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have := V.wts_sum mb mq mr 1 0 0 0 0
  simp only [mul_one, zero_mul, add_zero] at this
  rw [← this]

theorem Kz_bounds {i : ℕ} (hi : i < V.cells.length) {z : ℝ} (hz0 : ((V.cells[i]!).c.l : ℝ) ≤ z)
    (hz1 : z ≤ (V.cells[i]!).c.h) :
    ((V.cells[i]!).alo : ℝ) + (V.cells[i]!).c.β * z ≤ V.Kz mb mq mr i z ∧
      V.Kz mb mq mr i z ≤ (V.cells[i]!).c.α + (V.cells[i]!).c.β * z ∧
      ∀ s : ℝ, 48 ≤ s → z ≤ 2 - 2 / s → 1 < s * V.Kz mb mq mr i z := by
  have hW := Z_w1 hV (mb := mb) (mq := mq) (mr := mr)
  have hβ : ((V.cells.map VCell.c)[i]!).β = (V.cells[i]!).c.β := by rw [getBang_map _ hi]
  unfold VRec.Kz
  rw [hβ]
  have hfacts := fun x (hx : x ∈ V.Z mb mq mr) =>
    vert_cell hV (Z_mem hV hb0 hb1 hq0 hq1 hr0 hr1 hx).2 hi
  refine ⟨?_, ?_, fun s hs hz2 => ?_⟩
  · rw [← convex_const (V.Z mb mq mr) (fun x => x.1)
      (((V.cells[i]!).alo : ℝ) + (V.cells[i]!).c.β * z) hW]
    refine convex_le _ _ _ _ (fun x hx => (Z_mem hV hb0 hb1 hq0 hq1 hr0 hr1 hx).1) fun x hx => ?_
    obtain ⟨-, -, -, -, -, -, h, -⟩ := hfacts x hx
    have := qR h; linarith
  · rw [← convex_const (V.Z mb mq mr) (fun x => x.1)
      (((V.cells[i]!).c.α : ℝ) + (V.cells[i]!).c.β * z) hW]
    refine convex_le _ _ _ _ (fun x hx => (Z_mem hV hb0 hb1 hq0 hq1 hr0 hr1 hx).1) fun x hx => ?_
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hfacts x hx
    have := qR h; linarith
  · rw [← List.sum_map_mul_left]
    have := convex_gt (V.Z mb mq mr) (fun x => x.1) (fun x => s * (((x.2.2.cells[i]!).α : ℝ) +
      (V.cells[i]!).c.β * z)) 1 (fun x hx => (Z_mem hV hb0 hb1 hq0 hq1 hr0 hr1 hx).1)
      (fun x hx => by
        obtain ⟨-, -, -, -, -, -, -, -, hgood, e1, e2, e4, eg, eS⟩ := hfacts x hx
        rw [eg, eS] at hgood
        have hz0' : ((x.2.2.cells[i]!).l : ℝ) ≤ z := by rw [e1]; exact hz0
        have hz1' : z ≤ ((x.2.2.cells[i]!).h : ℝ) := by rw [e2]; exact hz1
        simp only [cellGoodJ, Bool.and_eq_true] at hgood
        have := (cellGood_sound hgood.1 z hz0' hz1').2.1 s (by push_cast; linarith) (by norm_num) hz2
        rw [e4] at this; exact this) hW
    convert this using 2
    apply List.map_congr_left; intro x _; ring

/-- The price line of the cell `i` at the network's point is below the mixture. -/
theorem Kz_line {i : ℕ} (hi : i < V.cells.length) {q : ℕ × PriceR ℤ}
    (hq : Prices.linesOne[(V.cells[i]!).k]? = some q) {z : ℝ}
    (hz0 : ((V.cells[i]!).c.l : ℝ) ≤ z) (hz1 : z ≤ (V.cells[i]!).c.h) :
    ((normP q).d : ℝ) + 2 * (normP q).w - (normP q).w *
        (if V.jr then (1 - mr) * V.rlo + mr * V.rhi else (V.rlo : ℝ)) +
      2 * (normP q).qh * ((1 - mq) * V.q0 + mq * V.q1) + (normP q).vB * ((1 - mb) * V.b0 + mb * V.b1) +
      ((normP q).u - (normP q).w) * z ≤ V.Kz mb mq mr i z := by
  have hβ : ((V.cells.map VCell.c)[i]!).β = (V.cells[i]!).c.β := by rw [getBang_map _ hi]
  have hW := Z_w1 hV (mb := mb) (mq := mq) (mr := mr)
  set np := normP q
  have hsum := V.wts_sum mb mq mr (np.d + 2 * np.w + (np.u - np.w) * z) np.vB (2 * np.qh) (-np.w) 0
  have hp := Z_proj hV (mb := mb) (mq := mq) (mr := mr) (fun pt => ((np.d : ℝ) + 2 * np.w +
    (np.u - np.w) * z) + np.vB * (pt.1 : ℝ) + 2 * np.qh * (pt.2.1 : ℝ) + -np.w * (pt.2.2.1 : ℝ) +
    0 * (if pt.2.2.2 then 1 else 0))
  beta_reduce at hp
  rw [← hp] at hsum
  have hle : ((V.Z mb mq mr).map fun x => x.1 * (((np.d : ℝ) + 2 * np.w + (np.u - np.w) * z) +
      np.vB * (x.2.1.1 : ℝ) + 2 * np.qh * (x.2.1.2.1 : ℝ) + -np.w * (x.2.1.2.2.1 : ℝ) +
      0 * (if x.2.1.2.2.2 then 1 else 0))).sum ≤ V.Kz mb mq mr i z := by
    unfold VRec.Kz
    rw [hβ]
    refine convex_le _ _ _ _ (fun x hx => (Z_mem hV hb0 hb1 hq0 hq1 hr0 hr1 hx).1) fun x hx => ?_
    obtain ⟨q', hq', -, -, h1, h2, -⟩ := vert_cell hV (Z_mem hV hb0 hb1 hq0 hq1 hr0 hr1 hx).2 hi
    rw [hq] at hq'
    cases hq'
    have k1 := qR h1; have k2 := qR h2
    simp only [vI] at k1 k2
    push_cast at k1 k2
    have := affine_between (I := (np.d : ℝ) + 2 * np.w - np.w * (x.2.1.2.2.1 : ℝ) +
      2 * np.qh * (x.2.1.2.1 : ℝ) + np.vB * (x.2.1.1 : ℝ)) (sl := (np.u : ℝ) - np.w)
      (α := ((x.2.2.cells[i]!).α : ℝ)) (β := (V.cells[i]!).c.β) k1 k2 hz0 hz1
    linarith
  rw [hsum] at hle
  linarith

end Mix

theorem vrow {V : VRec} (hV : vrecOK V = true) {i : ℕ} (hi : i < V.cells.length) :
    ∃ q, Prices.linesOne[(V.cells[i]!).k]? = some q ∧ 0 ≤ (normP q).w ∧ 0 ≤ (normP q).t := by
  obtain ⟨c, hc, -⟩ := vrec_cert0 hV
  obtain ⟨pt, hpt⟩ := vrec_vert hV hc
  obtain ⟨q, hq, hw, ht, -⟩ := vert_cell hV hpt hi
  exact ⟨q, hq, hw, ht⟩

/-- The capacity of a vertex mixture at the network. -/
theorem vcap {V : VRec} (hV : vrecOK V = true) (net : RedirectionIncidence E B)
    (hb0 : (V.b0 : ℝ) ≤ bDen net) (hb1 : bDen net ≤ V.b1) (hq0 : (V.q0 : ℝ) ≤ qDen net)
    (hq1 : qDen net ≤ V.q1) (hr0 : (V.rlo : ℝ) ≤ rDen net) (hr1 : rDen net ≤ V.rhi)
    (hs : 0 < (Fintype.card B : ℝ)) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (S : Finset E)
    {i : ℕ} (hi : i < V.cells.length)
    (hz0 : ((V.cells[i]!).c.l : ℝ) ≤ (S.card : ℝ) / Fintype.card B)
    (hz1 : (S.card : ℝ) / Fintype.card B ≤ (V.cells[i]!).c.h)
    {q : ℕ × PriceR ℤ} (hq : Prices.linesOne[(V.cells[i]!).k]? = some q)
    (τ' : ℝ) (hτ : τ' ≤ ((normP q).t : ℝ))
    (hK : 0 < (Fintype.card B : ℝ) * V.Kz (mu V.b0 V.b1 (bDen net)) (mu V.q0 V.q1 (qDen net))
      (mu V.rlo V.rhi (rDen net)) i ((S.card : ℝ) / Fintype.card B) -
      τ' * ((S ∩ privEdges net).card : ℝ)) :
    Capacity (topologyArray net (blockMu false net) u) S
      ((Fintype.card B : ℝ) * V.Kz (mu V.b0 V.b1 (bDen net)) (mu V.q0 V.q1 (qDen net))
      (mu V.rlo V.rhi (rDen net)) i ((S.card : ℝ) / Fintype.card B) -
      τ' * ((S ∩ privEdges net).card : ℝ)) := by
  obtain ⟨mb0, mb1, eb⟩ := mu_facts hb0 hb1
  obtain ⟨mq0, mq1, eq⟩ := mu_facts hq0 hq1
  obtain ⟨mr0, mr1, er⟩ := mu_facts hr0 hr1
  obtain ⟨q', hq', hw, -⟩ := vrow hV hi
  rw [hq] at hq'; cases hq'
  have hline := Kz_line hV mb0 mb1 mq0 mq1 mr0 mr1 hi hq hz0 hz1
  rw [← eb, ← eq] at hline
  set R : ℝ := if V.jr then (1 - mu V.rlo V.rhi (rDen net)) * V.rlo +
    mu V.rlo V.rhi (rDen net) * V.rhi else (V.rlo : ℝ) with hR
  have hRr : R ≤ rDen net := by
    rw [hR]; split_ifs
    · rw [← er]
    · exact hr0
  have hqm : q ∈ Prices.linesOne := List.mem_of_getElem? hq
  obtain ⟨ed, eu, ew, eqh, evB, et⟩ := normP_real q
  have hlv := lineValue_le_point net (q.2.real q.1) S (by rw [ew]; exact_mod_cast hw) hs hRr
  rw [ed, eu, ew, eqh, evB, et] at hlv
  have hp0 : (0 : ℝ) ≤ ((S ∩ privEdges net).card : ℝ) := Nat.cast_nonneg _
  have hτp := mul_le_mul_of_nonneg_right hτ hp0
  refine capacity_linesOne net u hu0 hu1 q hqm S _ hK (hlv.trans ?_)
  have h1 := mul_le_mul_of_nonneg_left hline hs.le
  linarith

theorem alphaSeq_mix (H e : ℕ → ℝ) (n A : ℕ) (s w0 w0h w1 μ : ℝ) :
    alphaSeq 1 (fun a => H a * (((1 - μ) * w0 + μ * w0h) - w1 * a / s)) e n A s 0 =
      (1 - μ) * alphaSeq 1 (fun a => H a * (w0 - w1 * a / s)) e n A s 0 +
        μ * alphaSeq 1 (fun a => H a * (w0h - w1 * a / s)) e n A s 0 := by
  unfold alphaSeq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem act_of_piece {V : VRec} (hV : vrecOK V = true) {vb : VBand} (hvb : vb ∈ V.bands)
    {side : Bool} {pc : Piece} (hp : vbandPiece vb side pc = true) {t : ℝ} (hl : (pc.l : ℝ) ≤ t)
    (hh : t ≤ pc.h) (hlast : t < pc.h ∨ pc.h = 2) : Act t vb := by
  obtain ⟨-, -, -, -, -, hbands, -⟩ := vrecOK_facts hV
  have hT2 := (vbandOK_facts (hbands vb hvb)).2.2.2.2.2.2.2.2.2.1
  simp only [vbandPiece, decide_eq_true_eq] at hp
  obtain ⟨e0, e1, -⟩ := hp
  refine ⟨(qR e0).trans hl, hh.trans (qR e1), ?_⟩
  rcases hlast with h | h
  · exact Or.inl (lt_of_lt_of_le h (qR e1))
  · right
    have : (2 : ℚ) ≤ vb.b.Tc := h ▸ e1
    exact le_antisymm hT2 this

theorem VRec.wts_side (V : VRec) (mb mq mr αl αh : ℝ) :
    (((V.wts mb mq mr).zip V.pts).map (fun y => y.1 * (if y.2.2.2.2 then αh else αl))).sum =
      (1 - (if V.jr then mr else 1)) * αl + (if V.jr then mr else 1) * αh := by
  unfold VRec.wts VRec.pts wts4 corners4
  cases V.jr <;> simp <;> ring

set_option maxHeartbeats 8000000 in
/-- **A vertex record covers its box.** -/
theorem vrec_record {V : VRec} (hV : vrecOK V = true) (net : RedirectionIncidence E B)
    (hb0 : (V.b0 : ℝ) ≤ bDen net) (hb1 : bDen net ≤ V.b1) (hq0 : (V.q0 : ℝ) ≤ qDen net)
    (hq1 : qDen net ≤ V.q1) (hr0 : (V.rlo : ℝ) ≤ rDen net) (hr1 : rDen net ≤ V.rhi)
    (d j : ℕ) (hs : 48 ≤ Fintype.card B)
    (hds : 7 * Fintype.card B ≤ 2 * d + 2) (hj : 2 ≤ j) (hjs : j ≤ 2 * Fintype.card B)
    (u : ℝ) (hu0 : 49 / 50 ≤ u) (hu1 : u ≤ 1) :
    ∃ (P : Finset E) (K β α : ℕ → ℝ),
      (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧ β (j - 1) = 0 ∧ α (j - 1) = 0 ∧
      (∀ S : Finset E, S.card + 2 ≤ j →
        CreditStateC (topologyArray net (blockMu false net) u) P K β α j S) ∧
      ((1 - bankLoss d j) ^ j)⁻¹ * (uniformProduct K j 0 * Real.exp (-α 0)) ≤
        degreeProfile (paper1Target / Fintype.card B) j := by
  classical
  obtain ⟨hlen, hpts, -, -, -, hbands, hsep, -, hLc⟩ := vrecOK_facts hV
  obtain ⟨mb0, mb1, eb⟩ := mu_facts hb0 hb1
  obtain ⟨mq0, mq1, eq⟩ := mu_facts hq0 hq1
  obtain ⟨mr0, mr1, er⟩ := mu_facts hr0 hr1
  set s : ℝ := (Fintype.card B : ℝ) with hsdef
  set mb := mu (V.b0 : ℝ) V.b1 (bDen net) with hmb
  set mq := mu (V.q0 : ℝ) V.q1 (qDen net) with hmq
  set mr := mu (V.rlo : ℝ) V.rhi (rDen net) with hmr
  have hs48 : (48 : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast hs
  have hs0 : 0 < s := by linarith
  have hdsR : 7 * s ≤ 2 * (d : ℝ) + 2 := by rw [hsdef]; exact_mod_cast hds
  have hjsR : (j : ℝ) ≤ 2 * s := by rw [hsdef]; exact_mod_cast hjs
  have hs1 : 0 ≤ 2 - 1 / s := by
    have : 1 / s ≤ 1 / 48 := one_div_le_one_div_of_le (by norm_num) hs48
    linarith
  have hs2 : 2 - 1 / s < 2 := by have : 0 < 1 / s := by positivity
                                 linarith
  have hex : ∀ a : ℕ, ∃ i < V.cells.length, ((V.cells[i]!).c.l : ℝ) ≤ min ((a : ℝ) / s) (2 - 1 / s) ∧
      min ((a : ℝ) / s) (2 - 1 / s) ≤ (V.cells[i]!).c.h ∧
      (∀ c ∈ V.certs, InCell c.js (V.cells[i]!).c.h (min ((a : ℝ) / s) (2 - 1 / s))) ∧
      (min ((a : ℝ) / s) (2 - 1 / s) < V.L → (V.cells[i]!).c.h ≤ V.L) := fun a =>
    vrec_cells hV _ (le_min (by positivity) hs1) (lt_of_le_of_lt (min_le_right _ _) hs2)
  choose idx hidx hil hih hin hiL using hex
  set K : ℕ → ℝ := fun a => s * V.Kz mb mq mr (idx a) ((a : ℝ) / s) with hKdef
  have hz : ∀ a, a + 2 ≤ j → (a : ℝ) / s ≤ 2 - 2 / s ∧ min ((a : ℝ) / s) (2 - 1 / s) = (a : ℝ) / s := by
    intro a ha
    have h1 : (a : ℝ) + 2 ≤ 2 * s := by
      have : (a : ℝ) + 2 ≤ j := by exact_mod_cast ha
      linarith
    have h2 : (a : ℝ) / s ≤ 2 - 2 / s := by
      rw [div_le_iff₀ hs0, sub_mul, div_mul_cancel₀ _ hs0.ne']; linarith
    have h3 : 1 / s > 0 := by positivity
    have h4 : 2 / s = 2 * (1 / s) := by ring
    exact ⟨h2, min_eq_left (by linarith)⟩
  have hcl' : ∀ a, a + 2 ≤ j → ((V.cells[idx a]!).c.l : ℝ) ≤ (a : ℝ) / s ∧
      (a : ℝ) / s ≤ (V.cells[idx a]!).c.h := by
    intro a ha
    have h1 := hil a
    have h2 := hih a
    rw [(hz a ha).2] at h1 h2
    exact ⟨h1, h2⟩
  have hin' : ∀ a, a + 2 ≤ j → ∀ c ∈ V.certs, InCell c.js (V.cells[idx a]!).c.h ((a : ℝ) / s) := by
    intro a ha c hc
    have := hin a c hc
    rwa [(hz a ha).2] at this
  have hKb := fun a (ha : a + 2 ≤ j) =>
    Kz_bounds hV mb0 mb1 mq0 mq1 mr0 mr1 (hidx a) (hcl' a ha).1 (hcl' a ha).2
  have hK1 : ∀ a, a + 2 ≤ j → 1 < K a := fun a ha => (hKb a ha).2.2 s hs48 (hz a ha).1
  have hcap0 : ∀ S : Finset E, S.card + 2 ≤ j →
      Capacity (topologyArray net (blockMu false net) u) S (K S.card) := by
    intro S hS
    obtain ⟨q, hq, -, ht⟩ := vrow hV (hidx S.card)
    have h := vcap hV net hb0 hb1 hq0 hq1 hr0 hr1 hs0 u (by linarith) hu1 S (hidx _)
      (hcl' _ hS).1 (hcl' _ hS).2 hq 0 (by exact_mod_cast ht)
      (by simp only [zero_mul, sub_zero]; have := hK1 _ hS; exact lt_trans one_pos this)
    simpa using h
  -- the vertex certificates
  set csf : ℝ → ℝ → List WVJ := fun αl αh => (V.Z mb mq mr).map
    (fun x => (x.1, x.2.2, if x.2.1.2.2.2 then αh else αl)) with hcsf
  have hcsok : ∀ αl αh, ∀ p ∈ csf αl αh, certOKJ p.2.1 = true ∧ 0 ≤ p.1 ∧
      p.2.1.g = 18351 / 200000 ∧ p.2.1.S0 = 48 ∧ p.2.1.C = V.C ∧ p.2.1.u0 = U0q ∧
      p.2.1.u1 = U1q ∧ shapeEq p.2.1.cells (V.cells.map VCell.c) = true := by
    intro αl αh p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hw, hm⟩ := Z_mem hV mb0 mb1 mq0 mq1 mr0 mr1 hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := vertOK_facts (hpts _ hm)
    exact ⟨h1, hw, h2, h3, h6, h4, h5, h7⟩
  have hcsw1 : ∀ αl αh, ((csf αl αh).map fun p => p.1).sum = 1 := by
    intro αl αh
    simp only [hcsf, List.map_map]
    exact Z_w1 hV
  set μs : ℝ := if V.jr then mr else 1 with hμs
  have hμ0 : 0 ≤ μs := by rw [hμs]; split_ifs <;> linarith
  have hμ1 : μs ≤ 1 := by rw [hμs]; split_ifs <;> linarith
  have hcsα : ∀ αl αh, ((csf αl αh).map fun p => p.1 * p.2.2).sum = (1 - μs) * αl + μs * αh := by
    intro αl αh
    have hp := Z_proj hV (mb := mb) (mq := mq) (mr := mr) (fun pt => if pt.2.2.2 then αh else αl)
    beta_reduce at hp
    simp only [hcsf, List.map_map]
    rw [hμs, ← V.wts_side mb mq mr αl αh, ← hp]
    rfl
  have hKc : ∀ αl αh, ∀ a < j - 1, 1 ≤ K a ∧ ∃ i < (V.cells.map VCell.c).length,
      (((V.cells.map VCell.c)[i]!).l : ℝ) ≤ a / s ∧
      (∀ p ∈ csf αl αh, InCell p.2.1.js ((V.cells.map VCell.c)[i]!).h ((a : ℝ) / s)) ∧
      K a ≤ s * ((csf αl αh).map fun p => p.1 * (((p.2.1.cells[i]!).α : ℝ) +
        ((V.cells.map VCell.c)[i]!).β * ((a : ℝ) / s))).sum := by
    intro αl αh a ha
    refine ⟨(hK1 a (by omega)).le, idx a, by simpa using hidx a, ?_, ?_, le_of_eq ?_⟩
    · rw [getBang_map _ (hidx a)]; exact (hcl' a (by omega)).1
    · intro p hp
      rw [getBang_map _ (hidx a)]
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      have hm := (Z_mem hV mb0 mb1 mq0 mq1 mr0 mr1 hx).2
      exact hin' a (by omega) _ (List.of_mem_zip hm).2
    · simp only [hKdef, VRec.Kz, hcsf, List.map_map]; rfl
  have hscal := fun αl αh hb => cert_scalar_vertices (csf αl αh) (V.cells.map VCell.c) V.C
    (hcsok αl αh) (hcsw1 αl αh) s hs48 d j hdsR hj hjsR K (hKc αl αh) hb
  set t : ℝ := ((j - 1 : ℕ) : ℝ) / s with htdef
  have hx0 : (0 : ℝ) ≤ s⁻¹ := inv_nonneg.2 hs0.le
  have hx1 : s⁻¹ ≤ (1 / 48 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) hs48
  by_cases hact : ∃ vb ∈ V.bands, Act t vb
  · obtain ⟨vb, hvb, hAct⟩ := hact
    have hlt2 : ∀ vb ∈ V.bands, vb.b.lo < vb.b.Tc ∧ vb.b.Tc ≤ 2 := fun vb h =>
      ⟨(vbandOK_facts (hbands vb h)).2.2.2.2.2.2.2.2.1,
        (vbandOK_facts (hbands vb h)).2.2.2.2.2.2.2.2.2.1⟩
    obtain ⟨hab, habh, habL, habv, habw0, habw1, ⟨ehL, ehv, ehw0, ehw1, ehH0, ehHc, ehe0, ehec⟩,
      hlo4, hloT, hT2, hLlo, hwp, hwL, hw0h, hw0hr, hw0lr, -, hw1c, hwpc, hkk, hsegs, hecell⟩ :=
      vbandOK_facts (hbands vb hvb)
    set b := vb.b with hbdef
    have hbne : V.bands ≠ [] := List.ne_nil_of_mem hvb
    have hL0 : (0 : ℚ) < V.L := (hLc.resolve_left hbne).1
    have hLt' : (V.L : ℝ) < t := by
      have h := (Rat.cast_lt (K := ℝ)).2 hLlo; linarith [hAct.1]
    have hLt : (V.L : ℝ) ≤ t := hLt'.le
    have htT : t ≤ b.Tc := hAct.2.1
    have hLTc : (V.L : ℝ) < b.Tc := by
      have h := (Rat.cast_lt (K := ℝ)).2 hLlo; have := qR hloT.le; linarith
    obtain ⟨-, -, -, -, -, hL0', hw1, hw0L, -⟩ := ABonus.ok_facts hab
    have hL0r : (0 : ℝ) < V.L := by exact_mod_cast hL0
    have hw1r : (0 : ℝ) ≤ b.w1 := by rw [← habw1]; exact_mod_cast hw1
    have hwpr : (0 : ℝ) ≤ b.wp := by exact_mod_cast hwp
    have hwLr : (0 : ℝ) ≤ vb.w0h - (b.w1 + b.wp) * V.L := by exact_mod_cast hwL
    have hw0hR : (vb.w0h : ℝ) ≤ b.w0 := by exact_mod_cast hw0h
    have hkkr : (1 : ℝ) < b.kk * 48 := by exact_mod_cast hkk
    set A₀ : ℕ := ⌈(V.L : ℝ) * s⌉₊ - 1 with hA₀
    have hc1 : 1 ≤ ⌈(V.L : ℝ) * s⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
    have hA0c : (A₀ : ℝ) + 1 = ⌈(V.L : ℝ) * s⌉₊ := by
      rw [hA₀, Nat.cast_sub hc1]; push_cast; ring
    have hA0lt : (A₀ : ℝ) < V.L * s := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ V.L * s by positivity)
      linarith
    have hA0L : (A₀ : ℝ) ≤ V.L * s := hA0lt.le
    have hLA0 : (V.L : ℝ) * s ≤ A₀ + 1 := by rw [hA0c]; exact Nat.le_ceil _
    have hA0j : A₀ + 2 ≤ j := by
      have h2 : (A₀ : ℝ) < ((j - 1 : ℕ) : ℝ) := by
        have : (V.L : ℝ) * s < t * s := mul_lt_mul_of_pos_right hLt' hs0
        rw [htdef, div_mul_cancel₀ _ hs0.ne'] at this
        linarith
      have h3 : A₀ < j - 1 := by exact_mod_cast h2
      omega
    have hzLt : ∀ a ≤ A₀, (a : ℝ) / s < V.L := by
      intro a ha
      rw [div_lt_iff₀ hs0]
      have : (a : ℝ) ≤ A₀ := by exact_mod_cast ha
      linarith
    have hzL : ∀ a ≤ A₀, (a : ℝ) / s ≤ V.L := fun a ha => (hzLt a ha).le
    have hzeq : ∀ a : ℕ, (a : ℝ) * s⁻¹ = a / s := fun a => (div_eq_mul_inv _ _).symm
    -- the segment of each early depth
    have hseg : ∀ a, a ≤ A₀ → ∃ sg ∈ b.segs, sg.l ≤ (V.cells[idx a]!).c.l ∧
        (∃ q, Prices.linesOne[(V.cells[idx a]!).k]? = some q ∧ sg.τ ≤ (normP q).t) ∧
        sg.k ≤ (V.cells[idx a]!).alo + (V.cells[idx a]!).c.β * (V.cells[idx a]!).c.l ∧
        sg.k ≤ (V.cells[idx a]!).alo + (V.cells[idx a]!).c.β * (V.cells[idx a]!).c.h ∧
        (V.cells[idx a]!).c.α + (V.cells[idx a]!).c.β * (V.cells[idx a]!).c.l ≤ sg.u ∧
        (V.cells[idx a]!).c.α + (V.cells[idx a]!).c.β * (V.cells[idx a]!).c.h ≤ sg.u ∧
        b.kk ≤ (V.cells[idx a]!).alo + ((V.cells[idx a]!).c.β - sg.τ) * (V.cells[idx a]!).c.l ∧
        b.kk ≤ (V.cells[idx a]!).alo + ((V.cells[idx a]!).c.β - sg.τ) * (V.cells[idx a]!).c.h ∧
        (sg.jt = true → sg.Bm ≤ vb.w0h - b.w1 * (V.cells[idx a]!).c.h) := by
      intro a ha
      have hh : (V.cells[idx a]!).c.h ≤ V.L := by
        have := hiL a (by rw [(hz a (by omega)).2]; exact hzLt a ha)
        exact_mod_cast this
      have hmem : V.cells[idx a]! ∈ V.cells := by
        rw [getElem!_pos V.cells _ (hidx a)]; exact List.getElem_mem _
      obtain ⟨q, hq, sg, hsg, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        vecellOK_facts (hecell _ hmem hh)
      exact ⟨sg, hsg, h1, ⟨q, hq, h2⟩, h3, h4, h5, h6, h7, h8, h9⟩
    choose! σ hσm hσl hσq hσk1 hσk2 hσM1 hσM2 hσkk1 hσkk2 hσBm using hseg
    have hσok : ∀ a ≤ A₀, segOK b V.L (σ a) = true := fun a ha => hsegs _ (hσm a ha)
    have hl' : ∀ a ≤ A₀, ((σ a).l : ℝ) ≤ (a : ℝ) / s := fun a ha =>
      (qR (hσl a ha)).trans (hcl' a (by omega)).1
    -- facts of the step functions
    obtain ⟨-, -, -, hHd, hed, -⟩ := ABonus.ok_facts hab
    have hHA := stepT_anti b.ab.H0 b.ab.Hc hHd
    have hH0 := stepT_nonneg b.ab.H0 b.ab.Hc hHd
    have heA := stepT_anti b.ab.e0 b.ab.ec hed
    have he0 := stepT_nonneg b.ab.e0 b.ab.ec hed
    set e : ℕ → ℝ := fun a => b.ab.eR (a * s⁻¹) with hedef
    set H : ℕ → ℝ := fun a => b.ab.HT (a * s⁻¹) with hHdef
    have heS : ∀ a ≤ A₀, e a ≤ stepQ b.ab.e0 b.ab.ec (σ a).l := by
      intro a ha
      simp only [hedef, ABonus.eR]
      rw [← stepT_cast, hzeq]; exact heA (hl' a ha)
    have hHS : ∀ a ≤ A₀, H a ≤ stepQ b.ab.H0 b.ab.Hc (σ a).l := by
      intro a ha
      simp only [hHdef, ABonus.HT]
      rw [← stepT_cast, hzeq]; exact hHA (hl' a ha)
    -- the interpolated reserve
    set w0r : ℝ := (1 - μs) * b.w0 + μs * vb.w0h with hw0rdef
    have hw0r_le : w0r ≤ b.w0 := by nlinarith
    have hw0h_le : (vb.w0h : ℝ) ≤ w0r := by nlinarith
    have hB0 : ∀ a ≤ A₀, (0 : ℝ) ≤ w0r - b.w1 * a / s := by
      intro a ha
      have h1 := mul_le_mul_of_nonneg_left (hzL a ha) hw1r
      have h3 : (b.w1 : ℝ) * (a : ℝ) / s = b.w1 * ((a : ℝ) / s) := mul_div_assoc _ _ _
      nlinarith [mul_nonneg hwpr hL0r.le]
    have hRes : ∀ a ≤ A₀, 0 ≤ (w0r - b.w1 * a / s) * s - b.wp * a := by
      intro a ha
      have e1 : (w0r - b.w1 * a / s) * s = w0r * s - b.w1 * a := by field_simp
      rw [e1]
      have h1 : (a : ℝ) ≤ V.L * s := le_trans (by exact_mod_cast ha) hA0L
      have h2 := mul_le_mul_of_nonneg_left h1 (add_nonneg hw1r hwpr)
      have h3 := mul_le_mul_of_nonneg_right hwLr hs0.le
      have h4 := mul_le_mul_of_nonneg_right hw0h_le hs0.le
      nlinarith
    have hres : w0r ≤ (((resConst b.sib).1 : ℚ) : ℝ) + (((resConst b.sib).2.1 : ℚ) : ℝ) * V.b0 -
        (((resConst b.sib).2.2.1 : ℚ) : ℝ) * rDen net := by
      have hX := resConst_X_nonneg b.sib
      have c1 : (b.w0 : ℝ) ≤ (((resConst b.sib).1 : ℚ) : ℝ) + (((resConst b.sib).2.1 : ℚ) : ℝ) * V.b0 -
          (((resConst b.sib).2.2.1 : ℚ) : ℝ) * V.rlo := by exact_mod_cast hw0lr
      have c2 : (vb.w0h : ℝ) ≤ (((resConst b.sib).1 : ℚ) : ℝ) + (((resConst b.sib).2.1 : ℚ) : ℝ) * V.b0 -
          (((resConst b.sib).2.2.1 : ℚ) : ℝ) * V.rhi := by exact_mod_cast hw0hr
      by_cases hjr : V.jr = true
      · have eμ : μs = mr := by rw [hμs, if_pos hjr]
        rw [hw0rdef, eμ, er]
        nlinarith [mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 mr1), mul_le_mul_of_nonneg_left c2 mr0]
      · have eμ : μs = 1 := by rw [hμs, if_neg hjr]
        rw [hw0rdef, eμ]
        nlinarith [mul_le_mul_of_nonneg_left hr1 hX]
    have hline : ∀ a ≤ A₀, (b.kk : ℝ) * s ≤ K a - (σ a).τ * a := by
      intro a ha
      have hl := hcl' a (by omega)
      have k1 : (b.kk : ℝ) + 0 * (V.cells[idx a]!).c.l ≤
          (V.cells[idx a]!).alo + ((V.cells[idx a]!).c.β - (σ a).τ) * (V.cells[idx a]!).c.l := by
        have := qR (hσkk1 a ha); push_cast at this; linarith
      have k2 : (b.kk : ℝ) + 0 * (V.cells[idx a]!).c.h ≤
          (V.cells[idx a]!).alo + ((V.cells[idx a]!).c.β - (σ a).τ) * (V.cells[idx a]!).c.h := by
        have := qR (hσkk2 a ha); push_cast at this; linarith
      have hkz := affine_between k1 k2 hl.1 hl.2
      have hlow := (hKb a (by omega)).1
      have e1 : s * (((V.cells[idx a]!).alo : ℝ) + ((V.cells[idx a]!).c.β - (σ a).τ) * ((a : ℝ) / s)) =
          s * (((V.cells[idx a]!).alo : ℝ) + (V.cells[idx a]!).c.β * ((a : ℝ) / s)) - (σ a).τ * a := by
        field_simp; ring
      show (b.kk : ℝ) * s ≤ s * V.Kz mb mq mr (idx a) ((a : ℝ) / s) - (σ a).τ * a
      have h5 := mul_le_mul_of_nonneg_left hlow hs0.le
      have h6 := mul_le_mul_of_nonneg_left hkz hs0.le
      nlinarith
    have hpa : ∀ S : Finset E, ((S ∩ privEdges net).card : ℝ) ≤ S.card := fun S => by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hτ0 : ∀ a ≤ A₀, (0 : ℝ) ≤ (σ a).τ := fun a ha => by
      obtain ⟨-, -, -, -, -, -, -, h, -⟩ := segOK_facts (hσok a ha); exact_mod_cast h
    have hκ : ∀ S : Finset E, S.card ≤ A₀ → 1 < K S.card - (σ S.card).τ * (S ∩ privEdges net).card := by
      intro S hS
      have h1 := hline _ hS
      have h2 := mul_le_mul_of_nonneg_left (hpa S) (hτ0 _ hS)
      have h3 : (1 : ℝ) < b.kk * s := by nlinarith
      linarith
    have hcap : ∀ S : Finset E, S.card ≤ A₀ → Capacity (topologyArray net (blockMu false net) u) S
        (K S.card - (σ S.card).τ * (S ∩ privEdges net).card) := by
      intro S hS
      obtain ⟨q, hq, hτq⟩ := hσq _ hS
      exact vcap hV net hb0 hb1 hq0 hq1 hr0 hr1 hs0 u (by linarith) hu1 S (hidx _)
        (hcl' _ (by omega)).1 (hcl' _ (by omega)).2 hq _ (qR hτq) (by linarith [hκ S hS])
    -- the tail budget
    have hD : ∀ a ≤ A₀, a + 2 ≤ j →
        betaSeq e (j - 1) A₀ s (a + 1) * s ≤ (σ a).U * ((j - 1 - a : ℕ) : ℝ) := by
      intro a ha haj
      obtain ⟨hl0, -, -, hU0, -, -, -, -, -, -, -, -, -, -, -, -, htok, hlast, htail, -⟩ :=
        segOK_facts (hσok a ha)
      have hbud := adaptive_budget (betaSeq e (j - 1) A₀ s) e b.ab.eR (j - 1) A₀ a s b.Tc V.L
        (σ a).l hs0 hLTc hA0L ha (by omega)
        (by
          have : t * s ≤ b.Tc * s := mul_le_mul_of_nonneg_right htT hs0.le
          rw [htdef, div_mul_cancel₀ _ hs0.ne'] at this; exact this)
        (by exact_mod_cast hl0) (hl' a ha) (heA.antitoneOn _) (fun z _ => he0 z) (fun k _ => he0 _)
        (fun k _ => le_rfl) (betaSeq_of_gt _ _ _ _ le_rfl) (fun k hk => betaSeq_succ _ _ _ _ hk)
      have hint := tail_integral b.ab.e0 b.ab.ec b.Tc (σ a).l ((σ a).pts b.ab) htok rfl
      rw [hlast] at hint
      have hTl : (0 : ℝ) < b.Tc - (σ a).l := by
        have := hl' a ha; have := hzL a ha; linarith
      have hval : (∫ z in ((σ a).l : ℝ)..V.L, ((b.Tc : ℝ) - z) * b.ab.eR z) / (b.Tc - (σ a).l)
          ≤ (σ a).U := by
        rw [div_le_iff₀ hTl]
        have : ∫ z in ((σ a).l : ℝ)..V.L, ((b.Tc : ℝ) - z) * b.ab.eR z =
            segSum (tailSegs b.ab.e0 b.ab.ec b.Tc ((σ a).pts b.ab)) := hint
        rw [this]
        have := qR htail; push_cast at this; linarith
      have hna : (0 : ℝ) < ((j - 1 - a : ℕ) : ℝ) := by
        have : 0 < j - 1 - a := by omega
        exact_mod_cast this
      have h1 := hbud.trans hval
      rw [div_le_iff₀ hna] at h1
      exact h1
    have hSG : ∀ a ≤ A₀, (0 : ℝ) ≤ (σ a).f ∧ 2 * ((σ a).f : ℝ) * (1 + (σ a).wb * (σ a).U) ≤ 1 ∧
        (0 : ℝ) ≤ (σ a).U ∧ (0 : ℝ) ≤ (σ a).wb ∧ ((σ a).f : ℝ) * (σ a).U * (σ a).M ≤ (σ a).E ∧
        ((σ a).E : ℝ) ≤ 1 ∧
        (0 : ℝ) ≤ (((σ a).c b.wp : ℚ) : ℝ) ∧
        ((stepQ b.ab.e0 b.ab.ec (σ a).l : ℚ) : ℝ) ≤ (((σ a).c b.wp : ℚ) : ℝ) * (σ a).d ∧
        ((stepQ b.ab.H0 b.ab.Hc (σ a).l : ℚ) : ℝ) ≤
          (2 - (σ a).E) * (σ a).f / (σ a).M +
            (2 - (σ a).E) * (σ a).f * (σ a).d * ((σ a).M - (σ a).u) ∧
        ((σ a).u : ℝ) ≤ (σ a).M ∧
        (b.w0 : ℝ) - b.w1 * (σ a).l ≤ (σ a).wb ∧ (0 : ℝ) ≤ (σ a).d ∧
        ((σ a).d : ℝ) * (σ a).M ^ 2 ≤ 1 ∧ (1 / 48 : ℝ) ≤ (σ a).k := by
      intro a ha
      obtain ⟨-, h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h15, h11, h12, h13, h14, -⟩ :=
        segOK_facts (hσok a ha)
      have r1 := qR h1; have r2 := qR h2; have r3 := qR h3; have r4 := qR h4; have r5 := qR h5
      have r6 := qR h6; have r8 := qR h8; have r9 := qR h9; have r10 := qR h10
      have r11 := qR h11; have r12 := qR h12; have r13 := qR h13; have r14 := qR h14
      have r15 := qR h15
      push_cast at r1 r2 r3 r4 r5 r6 r8 r9 r10 r11 r12 r13 r14 r15
      exact ⟨r1, r2, r3, r4, r5, r6, r8, r9, r10, r15, r11, r12, r13, r14⟩
    have hst := adaptive_statesJ (topologyArray net (blockMu false net) u) (privEdges net) K
      (fun a => (σ a).τ) (fun a => (σ a).wb) (fun a => (σ a).U) (fun a => (σ a).f)
      (fun a => (σ a).E) (fun a => (σ a).M) (fun a => (σ a).k) (fun a => (σ a).d) H e (fun a => (σ a).u) j A₀ s
      w0r b.w1 b.wp (1 / 48) hs0 (by linarith) (by norm_num) hwpr
      (fun a ha => (hSG a ha).1) (fun a ha => (hSG a ha).2.1) (fun a ha => (hSG a ha).2.2.1)
      (fun a ha => (hSG a ha).2.2.2.1) (fun a ha => (hSG a ha).2.2.2.2.1)
      (fun a ha => (hSG a ha).2.2.2.2.2.1) (fun a ha => hτ0 a ha) hB0
      (fun a ha => by
        have h1 := (hSG a ha).2.2.2.2.2.2.2.2.2.2.1
        have h2 := mul_le_mul_of_nonneg_left (hl' a ha) hw1r
        have h3 : (b.w1 : ℝ) * (a : ℝ) / s = b.w1 * ((a : ℝ) / s) := mul_div_assoc _ _ _
        show w0r - b.w1 * a / s ≤ (σ a).wb
        linarith)
      (fun a ha => by
        have hl := hcl' a (by omega)
        have m1 := qR (hσM1 a ha); have m2 := qR (hσM2 a ha)
        push_cast at m1 m2
        have hum := (hSG a ha).2.2.2.2.2.2.2.2.2.1
        have := (affine_upper m1 m2 hl.1 hl.2).trans hum
        show s * V.Kz mb mq mr (idx a) ((a : ℝ) / s) ≤ s * (σ a).M
        exact mul_le_mul_of_nonneg_left ((hKb a (by omega)).2.1.trans this) hs0.le)
      (fun a ha => by
        have hl := hcl' a (by omega)
        have k1 : ((σ a).k : ℝ) + 0 * (V.cells[idx a]!).c.l ≤
            (V.cells[idx a]!).alo + (V.cells[idx a]!).c.β * (V.cells[idx a]!).c.l := by
          have := qR (hσk1 a ha); push_cast at this; linarith
        have k2 : ((σ a).k : ℝ) + 0 * (V.cells[idx a]!).c.h ≤
            (V.cells[idx a]!).alo + (V.cells[idx a]!).c.β * (V.cells[idx a]!).c.h := by
          have := qR (hσk2 a ha); push_cast at this; linarith
        have hkz := affine_between k1 k2 hl.1 hl.2
        have hlow := (hKb a (by omega)).1
        show ((σ a).k : ℝ) * s ≤ s * V.Kz mb mq mr (idx a) ((a : ℝ) / s)
        nlinarith)
      (fun a ha => (hSG a ha).2.2.2.2.2.2.2.2.2.2.2.2.2)
      (fun a ha => (hSG a ha).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun a ha => (hSG a ha).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun a => (((σ a).c b.wp : ℚ) : ℝ))
      (fun a ha => by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj⟩ := segOK_facts (hσok a ha)
        cases hjt : (σ a).jt
        · left; simp only [ASeg.c, hjt]; push_cast; ring
        · right
          have hjo := hj hjt
          simp only [ASeg.jointOK, Bool.and_eq_true, decide_eq_true_eq] at hjo
          obtain ⟨⟨⟨⟨j1, j2⟩, j3⟩, j4⟩, j5⟩ := hjo
          refine ⟨(σ a).g, (σ a).R, (σ a).Bm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have := qR j1; push_cast at this; exact this
          · have := qR j2; push_cast at this; exact this
          · have := qR j3; push_cast at this; exact this
          · have := qR j4; push_cast at this; exact this
          · have hB := qR (hσBm a ha hjt); push_cast at hB
            have hl := (hcl' a (by omega)).2
            have h2 := mul_le_mul_of_nonneg_left hl hw1r
            have h3 : (b.w1 : ℝ) * (a : ℝ) / s = b.w1 * ((a : ℝ) / s) := mul_div_assoc _ _ _
            show ((σ a).Bm : ℝ) ≤ w0r - b.w1 * a / s
            linarith
          · have := qR j5; push_cast at this; exact this
          · simp only [ASeg.c, hjt, ite_true]; push_cast; ring)
      (fun a ha => (hSG a ha).2.2.2.2.2.2.1)
      (fun a _ => he0 _)
      (fun a ha => (heS a ha).trans (hSG a ha).2.2.2.2.2.2.2.1)
      (fun a _ => hH0 _)
      (fun a ha => by
        have hl := hcl' a (by omega)
        have m1 := qR (hσM1 a ha); have m2 := qR (hσM2 a ha)
        push_cast at m1 m2
        have := affine_upper m1 m2 hl.1 hl.2
        show s * V.Kz mb mq mr (idx a) ((a : ℝ) / s) ≤ s * (σ a).u
        exact mul_le_mul_of_nonneg_left ((hKb a (by omega)).2.1.trans this) hs0.le)
      (fun a ha => (hHS a ha).trans (hSG a ha).2.2.2.2.2.2.2.2.1)
      hRes hκ hcap
      (fun S hS => reserve_gen b.sib net hs0 u hu0 hu1 S _ (by linarith [hκ S hS]) (hcap S hS)
        w0r b.w1 b.wp V.b0 (rDen net) hb0 le_rfl hres (by exact_mod_cast hw1c)
        (by exact_mod_cast hwpc))
      hD (fun S _ hS => hK1 _ hS) (fun S _ hS => hcap0 S hS)
    -- the bonus, side by side
    have hsv : s⁻¹ ≤ (b.ab.v : ℝ) := by rw [habv]; push_cast; exact hx1
    have hbs := ABonus.bonus_sound b.ab hab s hs0 hsv j A₀ hA0j (by rw [habL]; exact hLt)
      (by rw [habL, ← div_eq_mul_inv, div_le_iff₀ hs0]; exact hA0L)
      (by rw [habL, ← div_eq_mul_inv, le_div_iff₀ hs0]; exact hLA0)
    have hbsh := ABonus.bonus_sound vb.abh habh s hs0 (by rw [ehv]; exact hsv) j A₀ hA0j
      (by rw [ehL, habL]; exact hLt)
      (by rw [ehL, habL, ← div_eq_mul_inv, div_le_iff₀ hs0]; exact hA0L)
      (by rw [ehL, habL, ← div_eq_mul_inv, le_div_iff₀ hs0]; exact hLA0)
    have eHT : vb.abh.HT = b.ab.HT := by
      show stepT vb.abh.H0 vb.abh.Hc = stepT b.ab.H0 b.ab.Hc; rw [ehH0, ehHc]
    have eeR : vb.abh.eR = b.ab.eR := by
      show stepT vb.abh.e0 vb.abh.ec = stepT b.ab.e0 b.ab.ec; rw [ehe0, ehec]
    have hw0e : ((b.ab.w0 : ℚ) : ℝ) = b.w0 := by rw [habw0]
    have hw1e : ((b.ab.w1 : ℚ) : ℝ) = b.w1 := by rw [habw1]
    have hw0he : ((vb.abh.w0 : ℚ) : ℝ) = vb.w0h := by rw [ehw0]
    have hw1he : ((vb.abh.w1 : ℚ) : ℝ) = b.w1 := by rw [ehw1, habw1]
    rw [hw0e, hw1e] at hbs
    rw [eHT, eeR, hw0he, hw1he] at hbsh
    set αl := alphaSeq 1 (fun a => H a * ((b.w0 : ℝ) - b.w1 * a / s)) e (j - 1) A₀ s 0 with hαl
    set αh := alphaSeq 1 (fun a => H a * ((vb.w0h : ℝ) - b.w1 * a / s)) e (j - 1) A₀ s 0 with hαh
    have hαnn : ∀ w : ℝ, vb.w0h ≤ w →
        0 ≤ alphaSeq 1 (fun a => H a * (w - b.w1 * a / s)) e (j - 1) A₀ s 0 := by
      intro w hw
      unfold alphaSeq
      refine Finset.sum_nonneg fun i hi => ?_
      have hiA : i ≤ A₀ := by have := Finset.mem_Ico.1 hi; omega
      have h1 := mul_le_mul_of_nonneg_left (hzL i hiA) hw1r
      have h3 : (b.w1 : ℝ) * (i : ℝ) / s = b.w1 * ((i : ℝ) / s) := mul_div_assoc _ _ _
      have : (0 : ℝ) ≤ w - b.w1 * i / s := by nlinarith [mul_nonneg hwpr hL0r.le]
      exact mul_nonneg (mul_nonneg zero_le_one (mul_nonneg (hH0 _) this))
        (betaSeq_nonneg e (j - 1) A₀ s (fun k _ => he0 _) _)
    have hαl0 : 0 ≤ αl := hαnn _ hw0hR
    have hαh0 : 0 ≤ αh := hαnn _ le_rfl
    have hbsl : ((b.ab.A0 : ℝ) * t - b.ab.A1) + s⁻¹ * (b.ab.B1 - b.ab.B0 * t) ≤ αl / s := hbs
    have hbsh' : ((vb.abh.A0 : ℝ) * t - vb.abh.A1) + s⁻¹ * (vb.abh.B1 - vb.abh.B0 * t) ≤
        αh / s := hbsh
    have hmix : alphaSeq 1 (fun a => H a * (w0r - b.w1 * a / s)) e (j - 1) A₀ s 0 =
        (1 - μs) * αl + μs * αh := alphaSeq_mix H e (j - 1) A₀ s b.w0 vb.w0h b.w1 μs
    have hscal' := hscal αl αh (fun p hp pc hpc hl hh hlast => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      obtain ⟨-, hm⟩ := Z_mem hV mb0 mb1 mq0 mq1 mr0 mr1 hx
      obtain ⟨-, -, -, -, -, -, -, -, hpcs⟩ := vertOK_facts (hpts _ hm)
      rcases Bool.or_eq_true _ _ ▸ hpcs pc hpc with h0 | hbd
      · simp only [zeroBonus, decide_eq_true_eq] at h0
        obtain ⟨a0, a1, b0', b1'⟩ := h0
        rw [a0, a1, b0', b1']
        simp only [Rat.cast_zero, zero_mul, sub_self, mul_zero, add_zero]
        split_ifs
        · exact mul_nonneg hαh0 (one_div_nonneg.2 hs0.le)
        · exact mul_nonneg hαl0 (one_div_nonneg.2 hs0.le)
      · obtain ⟨vb', hvb', hp'⟩ := List.any_eq_true.1 hbd
        have hA' : Act t vb' := act_of_piece hV hvb' hp' hl hh hlast
        have hD : bonR' vb' x.2.1.2.2.2 t s⁻¹ ≤ bonR' vb x.2.1.2.2.2 t s⁻¹ := by
          rw [act_unique hsep hlt2 hvb' hvb hA' hAct]
        simp only [vbandPiece, decide_eq_true_eq] at hp'
        obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hp'
        unfold bonR' at hD
        rw [e2, e3, e4, e5, one_div]
        show _ ≤ (if x.2.1.2.2.2 then αh else αl) * s⁻¹
        generalize x.2.1.2.2.2 = sd at hD ⊢
        cases sd
        · simp only [VBand.coef, Bool.false_eq_true, ite_false] at hD ⊢
          rw [← hbdef] at hD
          have := hD.trans hbsl
          rw [div_eq_mul_inv] at this
          exact this
        · simp only [VBand.coef, ite_true] at hD ⊢
          have := hD.trans hbsh'
          rw [div_eq_mul_inv] at this
          exact this)
    rw [hcsα, ← hmix] at hscal'
    exact ⟨privEdges net, K, betaSeq e (j - 1) A₀ s,
      alphaSeq 1 (fun a => H a * (w0r - b.w1 * a / s)) e (j - 1) A₀ s,
      fun a ha => (hK1 a ha).le, betaSeq_of_gt _ _ _ _ (by omega),
      alphaSeq_of_gt _ _ _ _ _ _ (by omega), hst, hscal'⟩
  · refine ⟨∅, K, fun _ => 0, fun _ => 0, fun a ha => (hK1 a ha).le, rfl, rfl, ?_, ?_⟩
    · intro S hS
      refine ⟨hK1 _ hS, le_rfl, K S.card, K S.card, 0, fun _ => 0, by linarith [hK1 _ hS],
        hcap0 S hS, le_rfl, zero_le_one, fun _ => le_rfl, ?_, hK1 _ hS, le_rfl, by simp, by simp,
        by simp [curvedGain]⟩
      intro e _
      simp [privInd]
    · have := hscal 0 0 (fun p hp pc hpc hl hh hlast => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
        obtain ⟨-, hm⟩ := Z_mem hV mb0 mb1 mq0 mq1 mr0 mr1 hx
        obtain ⟨-, -, -, -, -, -, -, -, hpcs⟩ := vertOK_facts (hpts _ hm)
        rcases Bool.or_eq_true _ _ ▸ hpcs pc hpc with h0 | hbd
        · simp only [zeroBonus, decide_eq_true_eq] at h0
          obtain ⟨a0, a1, b0', b1'⟩ := h0
          rw [a0, a1, b0', b1']; simp
        · exfalso
          obtain ⟨vb', hvb', hp'⟩ := List.any_eq_true.1 hbd
          exact hact ⟨vb', hvb', act_of_piece hV hvb' hp' hl hh hlast⟩)
      rw [hcsα] at this
      simpa using this

end PoissonReserve.Paper1
