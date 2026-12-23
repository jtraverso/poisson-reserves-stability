module

public import PoissonReserve.Paper1.WarmMain
public import PoissonReserve.Paper1.AdaptiveStatesJ
public import PoissonReserve.Paper1.AdBonus

/-!
# Warm records with the adaptive reader (09172–091755)

An adaptive record `ARec` carries the profile certificate and cells of a warm record, and a list of
time bands.  A band with time cap `T_c` carries the adaptive reserve (`w₀, w₁, w_p`), the
parameters of the adaptive reader on segments of `[0, L]` (`ASeg`), and the bonus certificate
`ABonus` (nonincreasing increments `e` and weights `H`).  Every early cell (`h ≤ L`) is attached to
a segment that starts before it.  The checks are those of `adaptive_statesC`, the tail budget of
`adaptive_budget` (with the exact integral `tail_integral`) and the bonus of `ABonus.bonus_sound`.

A piece of the profile walk either has no bonus or carries the bonus of a band whose time range
contains it; at each time the proof uses, among the bands of the pieces through it, one of
largest bonus.
`arec_record` gives the conclusion of `warm_record` for every network in the box.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1
open R019 R018

/-! ## Exact tail integrals of a step function -/

def tailSegs (e0 : ℚ) (ec : List (ℚ × ℚ)) (Tc : ℚ) : List ℚ → List Seg
  | a :: b :: rest =>
    (a, b, [Tc * stepQ e0 ec ((a + b) / 2), -stepQ e0 ec ((a + b) / 2)]) ::
      tailSegs e0 ec Tc (b :: rest)
  | _ => []

def tailOK (ec : List (ℚ × ℚ)) : List ℚ → Bool
  | a :: b :: rest => decide (a < b) && noCut a b ec && tailOK ec (b :: rest)
  | _ => true

theorem tailSegs_chain (e0 : ℚ) (ec : List (ℚ × ℚ)) (Tc : ℚ) :
    ∀ (pts : List ℚ) (a : ℚ), tailOK ec pts = true → pts.head? = some a →
      segsOK a (tailSegs e0 ec Tc pts) = true ∧ segsEnd a (tailSegs e0 ec Tc pts) = bpsLast pts
  | [], _, _, h => by simp at h
  | [x], a, _, h => by
    simp at h; subst h; simp [tailSegs, segsOK, segsEnd, bpsLast]
  | x :: y :: rest, a, hok, hh => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hxy, -⟩, hrest⟩ := hok
    obtain ⟨h1, h2⟩ := tailSegs_chain e0 ec Tc (y :: rest) y hrest rfl
    simp only [tailSegs, segsOK, segsEnd, bpsLast]
    refine ⟨?_, h2⟩
    simp [hxy.le, h1]

theorem tailSegs_mem (e0 : ℚ) (ec : List (ℚ × ℚ)) (Tc : ℚ) :
    ∀ (pts : List ℚ), tailOK ec pts = true → ∀ σ ∈ tailSegs e0 ec Tc pts,
      σ.1 < σ.2.1 ∧ noCut σ.1 σ.2.1 ec = true ∧
        σ.2.2 = [Tc * stepQ e0 ec ((σ.1 + σ.2.1) / 2), -stepQ e0 ec ((σ.1 + σ.2.1) / 2)]
  | [], _ => by simp [tailSegs]
  | [_], _ => by simp [tailSegs]
  | x :: y :: rest, hok => by
    simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hxy, hnc⟩, hrest⟩ := hok
    intro σ hσ
    simp only [tailSegs, List.mem_cons] at hσ
    rcases hσ with rfl | hσ
    · exact ⟨hxy, hnc, rfl⟩
    · exact tailSegs_mem e0 ec Tc (y :: rest) hrest σ hσ

/-- `∫_l^{last} (T_c - z) e(z) dz` as a finite sum. -/
theorem tail_integral (e0 : ℚ) (ec : List (ℚ × ℚ)) (Tc l : ℚ) (pts : List ℚ)
    (hok : tailOK ec pts = true) (hh : pts.head? = some l) :
    ∫ z in (l : ℝ)..(bpsLast pts : ℚ), ((Tc : ℝ) - z) * stepT e0 ec z =
      segSum (tailSegs e0 ec Tc pts) := by
  obtain ⟨h1, h2⟩ := tailSegs_chain e0 ec Tc pts l hok hh
  have := (integral_segs (fun z => ((Tc : ℝ) - z) * stepT e0 ec z) _ l h1 (fun σ hσ z hz => by
    obtain ⟨hlt, hnc, hp⟩ := tailSegs_mem e0 ec Tc pts hok σ hσ
    rw [hp, stepT_mid e0 ec σ.1 σ.2.1 hlt hnc z hz]
    simp only [evalP]; push_cast; ring)).2
  rw [h2] at this
  exact this

/-! ## Data and checker -/

/-- Parameters of the adaptive reader on the depths `a/s ≥ l` attached to a segment. -/
structure ASeg where
  (l τ wb U f E M k d : ℚ) (jt : Bool) (g R Bm : ℚ) (u : ℚ)

structure ABand where
  (lo Tc w0 w1 wp kk : ℚ) (sib : Bool) (segs : List ASeg) (ab : ABonus)

structure ARec where
  (cert : Cert)
  (tcells : List TCell)
  (b0 b1 q0 q1 rlo rhi : ℚ)
  (L : ℚ)
  (bands : List ABand)

def dummyBC : BonusCert := ⟨0, 0, 0, 0, 0, 0, 0, 0, [], 0, [], [], 0, 0, 0, 0⟩

/-- The warm record with the same profile and box, without bonus. -/
def ARec.base (A : ARec) : WRec :=
  ⟨A.cert, A.tcells, A.b0, A.b1, A.q0, A.q1, A.rlo, A.rhi, false, dummyBC, false, 0⟩

def ASeg.c (sg : ASeg) (wp : ℚ) : ℚ :=
  if sg.jt then sg.τ - (2 - sg.E) * sg.g * sg.U * max 0 (sg.τ * sg.wb + wp * sg.M - sg.R)
  else sg.τ - (2 - sg.E) * sg.f * sg.U * (sg.τ * sg.wb + wp * sg.M)

/-- The conditions of the joint step (`adaptive_state_joint`). -/
def ASeg.jointOK (sg : ASeg) (wp : ℚ) : Bool :=
  decide (1 ≤ 2 * sg.g * (1 + sg.wb * sg.U)) && decide (sg.U * sg.M ≤ 2 * sg.E * (1 + sg.wb * sg.U)) &&
  decide (sg.U * wp * sg.M ≤ sg.τ * (1 + sg.wb * sg.U)) && decide (0 ≤ sg.Bm) &&
  decide (sg.R * (1 + sg.wb * sg.U) ≤ (sg.k - 1 / 48) * sg.Bm * (sg.U * wp))

def ASeg.pts (sg : ASeg) (ab : ABonus) : List ℚ := sg.l :: ab.bps.filter (fun x => decide (sg.l < x))

def segOK (b : ABand) (L : ℚ) (sg : ASeg) : Bool :=
  decide (0 ≤ sg.l) && decide (0 ≤ sg.f) && decide (2 * sg.f * (1 + sg.wb * sg.U) ≤ 1) &&
  decide (0 ≤ sg.U) && decide (0 ≤ sg.wb) && decide (sg.f * sg.U * sg.M ≤ sg.E) &&
  decide (sg.E ≤ 1) && decide (0 ≤ sg.τ) && decide (0 ≤ sg.c b.wp) &&
  decide (stepQ b.ab.e0 b.ab.ec sg.l ≤ sg.c b.wp * sg.d) &&
  decide (stepQ b.ab.H0 b.ab.Hc sg.l ≤
    (2 - sg.E) * sg.f / sg.M + (2 - sg.E) * sg.f * sg.d * (sg.M - sg.u)) &&
  decide (sg.u ≤ sg.M) && decide (b.w0 - b.w1 * sg.l ≤ sg.wb) && decide (0 ≤ sg.d) && decide (sg.d * sg.M ^ 2 ≤ 1) &&
  decide (1 / 48 ≤ sg.k) && tailOK b.ab.ec (sg.pts b.ab) && decide (bpsLast (sg.pts b.ab) = L) &&
  decide (segSum (tailSegs b.ab.e0 b.ab.ec b.Tc (sg.pts b.ab)) ≤ (b.Tc - sg.l) * sg.U) &&
  (!sg.jt || sg.jointOK b.wp)

/-- The segment test of one early cell, given its price row. -/
def ecellSeg (b : ABand) (t : ℚ) (c : Cell) (sg : ASeg) : Bool :=
  decide (sg.l ≤ c.l) && decide (sg.τ ≤ t) &&
  decide (sg.k ≤ c.α + c.β * c.l) && decide (sg.k ≤ c.α + c.β * c.h) &&
  decide (c.α + c.β * c.l ≤ sg.u) && decide (c.α + c.β * c.h ≤ sg.u) &&
  decide (b.kk ≤ c.α + (c.β - sg.τ) * c.l) && decide (b.kk ≤ c.α + (c.β - sg.τ) * c.h) &&
  (!sg.jt || decide (sg.Bm ≤ b.w0 - b.w1 * c.h))

def ecellOK (b : ABand) (tc : TCell) : Bool :=
  match normPriceAt tc.k with
  | none => false
  | some np => b.segs.any (ecellSeg b np.t tc.c)

def bandOK (A : ARec) (b : ABand) : Bool :=
  b.ab.ok && decide (b.ab.L = A.L) && decide (b.ab.v = 1 / 48) && decide (b.ab.w0 = b.w0) &&
  decide (b.ab.w1 = b.w1) && decide (1 / 4 ≤ b.lo) && decide (b.lo ≤ b.Tc) && decide (b.Tc ≤ 2) &&
  decide (A.L < b.lo) && decide (0 ≤ b.wp) && decide (0 ≤ b.w0 - (b.w1 + b.wp) * A.L) &&
  decide (b.w0 ≤ (resConst b.sib).1 + (resConst b.sib).2.1 * A.b0 - (resConst b.sib).2.2.1 * A.rhi) &&
  decide ((resConst b.sib).2.2.2.1 ≤ b.w1) && decide ((resConst b.sib).2.2.2.2 ≤ b.wp) &&
  decide (1 < b.kk * 48) && b.segs.all (segOK b A.L) &&
  A.tcells.all (fun tc => !decide (tc.c.h ≤ A.L) || ecellOK b tc)

/-- The bonus of a band at time `t` and step `x`. -/
def ABand.bonR (b : ABand) (t x : ℝ) : ℝ :=
  ((b.ab.A0 : ℝ) * t - b.ab.A1) + x * (b.ab.B1 - b.ab.B0 * t)

def bandPiece (b : ABand) (pc : Piece) : Bool :=
  decide (b.lo ≤ pc.l ∧ pc.h ≤ b.Tc ∧ pc.A0 = b.ab.A0 ∧ pc.A1 = b.ab.A1 ∧ pc.B0 = b.ab.B0 ∧
    pc.B1 = b.ab.B1)

def apieceOK (A : ARec) (pc : Piece) : Bool := zeroBonus pc || A.bands.any (fun b => bandPiece b pc)

def arecOK (A : ARec) : Bool :=
  certOK A.cert && cellsEq A.cert.cells (A.tcells.map TCell.c) &&
  decide (A.cert.g = 18351 / 200000) && decide (A.cert.S0 = 48) &&
  decide (A.cert.u0 = U0q) && decide (A.cert.u1 = U1q) &&
  A.tcells.all (fun tc => tcellOK A.base ⟨tc.c, tc.k, false⟩) &&
  A.cert.pieces.all (apieceOK A) && A.bands.all (bandOK A) &&
  A.tcells.all (fun tc => decide (tc.c.h ≤ A.L) || decide (A.L ≤ tc.c.l)) &&
  A.tcells.any (fun tc => decide (tc.c.h = A.L)) && decide (0 < A.L)

theorem arecOK_facts {A : ARec} (h : arecOK A = true) :
    certOK A.cert = true ∧ A.cert.cells = A.tcells.map TCell.c ∧ A.cert.g = 18351 / 200000 ∧
    A.cert.S0 = 48 ∧ A.cert.u0 = U0q ∧ A.cert.u1 = U1q ∧
    (∀ tc ∈ A.tcells, tcellOK A.base ⟨tc.c, tc.k, false⟩ = true) ∧
    (∀ pc ∈ A.cert.pieces, apieceOK A pc = true) ∧ (∀ b ∈ A.bands, bandOK A b = true) ∧
    (∀ tc ∈ A.tcells, tc.c.h ≤ A.L ∨ A.L ≤ tc.c.l) ∧ (∃ tc ∈ A.tcells, tc.c.h = A.L) ∧
    0 < A.L := by
  simp only [arecOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨h1, cellsEq_eq h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13⟩

theorem segOK_facts {b : ABand} {L : ℚ} {sg : ASeg} (h : segOK b L sg = true) :
    0 ≤ sg.l ∧ 0 ≤ sg.f ∧ 2 * sg.f * (1 + sg.wb * sg.U) ≤ 1 ∧ 0 ≤ sg.U ∧ 0 ≤ sg.wb ∧
    sg.f * sg.U * sg.M ≤ sg.E ∧ sg.E ≤ 1 ∧ 0 ≤ sg.τ ∧ 0 ≤ sg.c b.wp ∧
    stepQ b.ab.e0 b.ab.ec sg.l ≤ sg.c b.wp * sg.d ∧
    stepQ b.ab.H0 b.ab.Hc sg.l ≤
      (2 - sg.E) * sg.f / sg.M + (2 - sg.E) * sg.f * sg.d * (sg.M - sg.u) ∧
    sg.u ≤ sg.M ∧ b.w0 - b.w1 * sg.l ≤ sg.wb ∧ 0 ≤ sg.d ∧ sg.d * sg.M ^ 2 ≤ 1 ∧ 1 / 48 ≤ sg.k ∧
    tailOK b.ab.ec (sg.pts b.ab) = true ∧ bpsLast (sg.pts b.ab) = L ∧
    segSum (tailSegs b.ab.e0 b.ab.ec b.Tc (sg.pts b.ab)) ≤ (b.Tc - sg.l) * sg.U ∧
    (sg.jt = true → sg.jointOK b.wp = true) := by
  simp only [segOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h, hj⟩ := h
  refine ⟨by tauto, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
    by tauto, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
    by tauto, ?_⟩
  intro hjt; rcases hj with h | h
  · simp [hjt] at h
  · exact h

theorem bandOK_facts {A : ARec} {b : ABand} (h : bandOK A b = true) :
    b.ab.ok = true ∧ b.ab.L = A.L ∧ b.ab.v = 1 / 48 ∧ b.ab.w0 = b.w0 ∧ b.ab.w1 = b.w1 ∧
    1 / 4 ≤ b.lo ∧ b.lo ≤ b.Tc ∧ b.Tc ≤ 2 ∧ A.L < b.lo ∧ 0 ≤ b.wp ∧
    0 ≤ b.w0 - (b.w1 + b.wp) * A.L ∧
    b.w0 ≤ (resConst b.sib).1 + (resConst b.sib).2.1 * A.b0 - (resConst b.sib).2.2.1 * A.rhi ∧
    (resConst b.sib).2.2.2.1 ≤ b.w1 ∧ (resConst b.sib).2.2.2.2 ≤ b.wp ∧ 1 < b.kk * 48 ∧
    (∀ sg ∈ b.segs, segOK b A.L sg = true) ∧
    (∀ tc ∈ A.tcells, tc.c.h ≤ A.L → ecellOK b tc = true) := by
  simp only [bandOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, fun tc htc hh => ?_⟩
  rcases h17 tc htc with h | h
  · exact absurd hh h
  · exact h

theorem ecellOK_facts {b : ABand} {tc : TCell} (h : ecellOK b tc = true) :
    ∃ q, Prices.linesOne[tc.k]? = some q ∧ ∃ sg ∈ b.segs, sg.l ≤ tc.c.l ∧ sg.τ ≤ (normP q).t ∧
      sg.k ≤ tc.c.α + tc.c.β * tc.c.l ∧ sg.k ≤ tc.c.α + tc.c.β * tc.c.h ∧
      tc.c.α + tc.c.β * tc.c.l ≤ sg.u ∧ tc.c.α + tc.c.β * tc.c.h ≤ sg.u ∧
      b.kk ≤ tc.c.α + (tc.c.β - sg.τ) * tc.c.l ∧ b.kk ≤ tc.c.α + (tc.c.β - sg.τ) * tc.c.h ∧
      (sg.jt = true → sg.Bm ≤ b.w0 - b.w1 * tc.c.h) := by
  unfold ecellOK at h
  rw [normPriceAt_match] at h
  split at h
  · simp at h
  · rename_i q hq
    refine ⟨q, hq, ?_⟩
    obtain ⟨sg, hsg, h⟩ := List.any_eq_true.1 h
    simp only [ecellSeg, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    refine ⟨sg, hsg, h1, h2, h3, h4, h5, h6, h7, h8, fun hjt => ?_⟩
    rcases h9 with h | h
    · simp [hjt] at h
    · exact h

/-! ## Cells, capacities and the reserve -/

theorem tcell_row {R : WRec} {c : Cell} {k : ℕ} {q : ℕ × PriceR ℤ}
    (h : tcellOK R ⟨c, k, false⟩ = true) (hq : Prices.linesOne[k]? = some q) :
    0 ≤ (normP q).w ∧ 0 ≤ (normP q).t ∧
      boxI R (normP q) + ((normP q).u - (normP q).w) * c.l ≤ c.α + c.β * c.l ∧
      boxI R (normP q) + ((normP q).u - (normP q).w) * c.h ≤ c.α + c.β * c.h := by
  unfold tcellOK at h
  rw [normPriceAt_match] at h
  split at h
  · simp at h
  · rename_i q' hq'
    have hqq : q = q' := Option.some.inj (hq.symm.trans hq')
    subst hqq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hw, ht⟩, hl⟩, hh⟩, -⟩ := h
    exact ⟨hw, ht, hl, hh⟩

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- **Capacity of a cell with any credit below the credit of its price row.** -/
theorem tcell_capacity_row {R : WRec} {c : Cell} {k : ℕ} {q : ℕ × PriceR ℤ}
    (htc : tcellOK R ⟨c, k, false⟩ = true) (hq : Prices.linesOne[k]? = some q)
    (net : RedirectionIncidence E B) (hbox : InBox R net) (hs : 0 < (Fintype.card B : ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (S : Finset E)
    (hz0 : (c.l : ℝ) ≤ (S.card : ℝ) / Fintype.card B)
    (hz1 : (S.card : ℝ) / Fintype.card B ≤ c.h)
    (τ' : ℝ) (hτq : τ' ≤ ((normP q).t : ℝ))
    (hK : 0 < (Fintype.card B : ℝ) * (c.α + c.β * ((S.card : ℝ) / Fintype.card B)) -
      τ' * ((S ∩ privEdges net).card : ℝ)) :
    Capacity (topologyArray net (blockMu false net) u) S
      ((Fintype.card B : ℝ) * (c.α + c.β * ((S.card : ℝ) / Fintype.card B)) -
        τ' * ((S ∩ privEdges net).card : ℝ)) := by
  obtain ⟨hw, -, hl, hh⟩ := tcell_row htc hq
  have hqm : q ∈ Prices.linesOne := List.mem_of_getElem? hq
  obtain ⟨hq0, hq1, hb0, hb1, hr⟩ := hbox
  obtain ⟨ed, eu, ew, eqh, evB, et⟩ := normP_real q
  have hlv := lineValue_le_rank net (q.2.real q.1) S (by rw [ew]; exact_mod_cast hw) hs
    hq0 hq1 hb0 hb1 hr
  rw [ed, eu, ew, eqh, evB, et] at hlv
  set z : ℝ := (S.card : ℝ) / Fintype.card B
  have hI : ((boxI R (normP q) : ℚ) : ℝ) + (((normP q).u - (normP q).w : ℚ) : ℝ) * z ≤
      c.α + c.β * z := by
    refine affine_between (l := c.l) (h := c.h) ?_ ?_ hz0 hz1
    · exact_mod_cast hl
    · exact_mod_cast hh
  have hbox' : ((boxI R (normP q) : ℚ) : ℝ) = ((normP q).d : ℝ) + 2 * ((normP q).w : ℝ) -
      ((normP q).w : ℝ) * (R.rlo : ℝ) +
      max (2 * ((normP q).qh : ℝ) * (R.q0 : ℝ)) (2 * ((normP q).qh : ℝ) * (R.q1 : ℝ)) +
      max (((normP q).vB : ℝ) * (R.b0 : ℝ)) (((normP q).vB : ℝ) * (R.b1 : ℝ)) := by
    simp only [boxI, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, qmax_cast, Rat.cast_ofNat]
  have hp0 : (0 : ℝ) ≤ ((S ∩ privEdges net).card : ℝ) := Nat.cast_nonneg _
  have hτp : τ' * ((S ∩ privEdges net).card : ℝ) ≤
      ((normP q).t : ℝ) * ((S ∩ privEdges net).card : ℝ) :=
    mul_le_mul_of_nonneg_right hτq hp0
  refine capacity_linesOne net u hu0 hu1 q hqm S _ hK (hlv.trans ?_)
  have h1 := mul_le_mul_of_nonneg_left hI hs.le
  push_cast at h1
  rw [hbox'] at h1
  linarith

/-- The reserve of a band. -/
theorem band_reserve {A : ARec} {b : ABand} (hb : bandOK A b = true)
    (net : RedirectionIncidence E B) (hbox : InBox A.base net) (hrhi : rDen net ≤ A.rhi)
    (hs : 0 < (Fintype.card B : ℝ)) (u : ℝ) (hu0 : 49 / 50 ≤ u) (hu1 : u ≤ 1) (S : Finset E)
    (κ : ℝ) (hκ : 0 < κ) (hcap : Capacity (topologyArray net (blockMu false net) u) S κ) :
    ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Sᶜ, (∑ f ∈ Sᶜ, condMatrix (topologyArray net (blockMu false net) u) S e f * v f) ≤
        privInd (privEdges net) e) ∧
      ((b.w0 : ℝ) - b.w1 * S.card / Fintype.card B) * Fintype.card B -
        b.wp * (S ∩ privEdges net).card ≤ ∑ e ∈ Sᶜ, v e := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hw0, hw1, hwp, -⟩ := bandOK_facts hb
  obtain ⟨-, -, hb0, -, -⟩ := hbox
  have hB : (A.b0 : ℝ) * Fintype.card B ≤ (branchBlocks net).card := by
    have := (le_div_iff₀ hs).1 hb0; simpa [bDen, ARec.base] using this
  have hΔ : 2 * (Fintype.card B : ℝ) - Fintype.card E ≤ A.rhi * Fintype.card B := by
    have := (div_le_iff₀ hs).1 hrhi; simpa [rDen] using this
  have hw0r : ((b.w0 : ℚ) : ℝ) ≤ (((resConst b.sib).1 + (resConst b.sib).2.1 * A.b0 -
      (resConst b.sib).2.2.1 * A.rhi : ℚ) : ℝ) := by exact_mod_cast hw0
  have hw1r : (((resConst b.sib).2.2.2.1 : ℚ) : ℝ) ≤ b.w1 := by exact_mod_cast hw1
  have hwpr : (((resConst b.sib).2.2.2.2 : ℚ) : ℝ) ≤ b.wp := by exact_mod_cast hwp
  have ha : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ (S ∩ privEdges net).card := Nat.cast_nonneg _
  cases hsb : b.sib
  · obtain ⟨v, hv0, hvf, hvk⟩ := sibling_reserve0 net S hu0 hu1 κ hκ hcap
    refine ⟨v, hv0, hvf, ?_⟩
    simp only [hsb, resConst, Bool.false_eq_true, ite_false] at hw0r hw1r hwpr
    push_cast at hw0r hw1r hwpr
    simp only [resK, resKp] at hvk
    refine reserve_combine (C0 := 2 + 4 * (3/25) + 2 * (1488/14425)) (S8 := 0)
      (X := 7 + 34 * (3/25) + 23 * (1008/14725) + 35 * (1488/14425 - 1008/14725))
      (Y := 1 + 14 * (3/25) + 9 * (1008/14725) + 13 * (1488/14425 - 1008/14725))
      (Z := 2 - 4 * (3/25) - 2 * (1488/14425)) hs le_rfl (by norm_num) ha hp hB hΔ
      (by linarith) (by linarith) (by linarith) ?_
    linarith
  · obtain ⟨v, hv0, hvf, hvk⟩ := sibling_reserve net S hu0 hu1 κ hκ hcap
    refine ⟨v, hv0, hvf, ?_⟩
    simp only [hsb, resConst, ite_true] at hw0r hw1r hwpr
    push_cast at hw0r hw1r hwpr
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

theorem arec_goodCell {A : ARec} (hA : arecOK A = true) {tc : TCell} (htc : tc ∈ A.tcells) :
    cellGood A.cert.g A.cert.S0 A.cert.A A.cert.B A.cert.err A.cert.hs tc.c = true := by
  obtain ⟨hcert, hcells, -⟩ := arecOK_facts hA
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hcert
  obtain ⟨-, -, -, -, -, -, -, -, -, hcf, -⟩ := hcert
  refine cellsFrom_mem_ok _ A.cert.cells 0 hcf _ ?_
  rw [hcells]; exact List.mem_map.2 ⟨tc, htc, rfl⟩

/-- The cells cover `[0,2]`; below `L`, by cells ending before `L`. -/
theorem arec_cells {A : ARec} (hA : arecOK A = true) (z : ℝ) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    ∃ tc ∈ A.tcells, (tc.c.l : ℝ) ≤ z ∧ z ≤ tc.c.h ∧ (z ≤ A.L → tc.c.h ≤ A.L) := by
  obtain ⟨hcert, hcells, -, -, -, -, -, -, -, hsplit, ⟨tcL, htcL, hhL⟩, -⟩ := arecOK_facts hA
  have hok := hcert
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hok
  obtain ⟨-, -, -, -, -, -, -, -, -, hcf, -⟩ := hok
  have hcov := cellsFrom_cover _ (fun c h => cellGood_lt h) A.cert.cells 0 hcf
  obtain ⟨c, hc, -, h1, h2⟩ := hcov z (by simpa using hz0) hz2
  rw [hcells] at hc
  obtain ⟨tc, htcm, rfl⟩ := List.mem_map.1 hc
  rcases hsplit tc htcm with hh | hl
  · exact ⟨tc, htcm, h1, h2, fun _ => hh⟩
  · by_cases hzL : z ≤ A.L
    · have hLl : (A.L : ℝ) ≤ tc.c.l := by exact_mod_cast hl
      have hzeq : z = A.L := le_antisymm hzL (hLl.trans h1)
      have hlt := cellGood_lt (arec_goodCell hA htcL)
      refine ⟨tcL, htcL, ?_, ?_, fun _ => hhL.le⟩
      · rw [hzeq]; have : tcL.c.l ≤ A.L := hhL ▸ hlt.le; exact_mod_cast this
      · rw [hzeq, hhL]
    · exact ⟨tc, htcm, h1, h2, fun h => absurd h hzL⟩

/-- An affine function nonnegative at both ends of an interval. -/
theorem affine_nonneg {p q u0 u1 u : ℝ} (h0 : u0 ≤ u) (h1 : u ≤ u1) (hp0 : 0 ≤ p + q * u0)
    (hp1 : 0 ≤ p + q * u1) : 0 ≤ p + q * u := by
  rcases eq_or_lt_of_le (h0.trans h1) with he | hlt
  · have : u = u0 := by linarith
    rw [this]; exact hp0
  · have k1 := mul_nonneg (sub_nonneg.2 h1) hp0
    have k2 := mul_nonneg (sub_nonneg.2 h0) hp1
    have key : (u1 - u0) * (p + q * u) = (u1 - u) * (p + q * u0) + (u - u0) * (p + q * u1) := by
      ring
    have hm : 0 ≤ (u1 - u0) * (p + q * u) := by rw [key]; linarith
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg (sub_pos.2 hlt) hneg
    linarith

/-- A function affine in each variable, nonnegative at the corners of a rectangle. -/
theorem bilinear_nonneg {a b c d t0 t1 x0 x1 t x : ℝ} (ht0 : t0 ≤ t) (ht1 : t ≤ t1)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h00 : 0 ≤ a + b * t0 + c * x0 + d * t0 * x0) (h01 : 0 ≤ a + b * t0 + c * x1 + d * t0 * x1)
    (h10 : 0 ≤ a + b * t1 + c * x0 + d * t1 * x0) (h11 : 0 ≤ a + b * t1 + c * x1 + d * t1 * x1) :
    0 ≤ a + b * t + c * x + d * t * x := by
  have hx0' : 0 ≤ (a + c * x0) + (b + d * x0) * t :=
    affine_nonneg ht0 ht1 (h00.trans_eq (by ring)) (h10.trans_eq (by ring))
  have hx1' : 0 ≤ (a + c * x1) + (b + d * x1) * t :=
    affine_nonneg ht0 ht1 (h01.trans_eq (by ring)) (h11.trans_eq (by ring))
  exact (affine_nonneg (p := a + b * t) (q := c + d * t) hx0 hx1 (hx0'.trans_eq (by ring))
    (hx1'.trans_eq (by ring))).trans_eq (by ring)

instance : Inhabited ASeg := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, false, 0, 0, 0, 0⟩⟩

theorem qR {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

set_option maxHeartbeats 4000000 in
/-- **An adaptive record covers its box.** -/
theorem arec_record {A : ARec} (hA : arecOK A = true) (net : RedirectionIncidence E B)
    (hbox : InBox A.base net) (hrhi : rDen net ≤ A.rhi) (d j : ℕ) (hs : 48 ≤ Fintype.card B)
    (hds : 7 * Fintype.card B ≤ 2 * d + 2) (hj : 2 ≤ j) (hjs : j ≤ 2 * Fintype.card B)
    (u : ℝ) (hu0 : 49 / 50 ≤ u) (hu1 : u ≤ 1) :
    ∃ (P : Finset E) (K β α : ℕ → ℝ),
      (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧ β (j - 1) = 0 ∧ α (j - 1) = 0 ∧
      (∀ S : Finset E, S.card + 2 ≤ j →
        CreditStateC (topologyArray net (blockMu false net) u) P K β α j S) ∧
      ((1 - bankLoss d j) ^ j)⁻¹ * (uniformProduct K j 0 * Real.exp (-α 0)) ≤
        degreeProfile (paper1Target / Fintype.card B) j := by
  classical
  obtain ⟨hcert, hcells, hg, hS0, hu0c, hu1c, htc, hpcs, hbands, -, -, hL0⟩ :=
    arecOK_facts hA
  set s : ℝ := (Fintype.card B : ℝ) with hsdef
  have hs48 : (48 : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast hs
  have hs0 : 0 < s := by linarith
  have hdsR : 7 * s ≤ 2 * (d : ℝ) + 2 := by rw [hsdef]; exact_mod_cast hds
  have hjsR : (j : ℝ) ≤ 2 * s := by rw [hsdef]; exact_mod_cast hjs
  have hex : ∀ a : ℕ, ∃ tc ∈ A.tcells, (tc.c.l : ℝ) ≤ min ((a : ℝ) / s) 2 ∧
      min ((a : ℝ) / s) 2 ≤ tc.c.h ∧ (min ((a : ℝ) / s) 2 ≤ A.L → tc.c.h ≤ A.L) := fun a =>
    arec_cells hA _ (le_min (by positivity) (by norm_num)) (min_le_right _ _)
  choose tc htcm htcl htch htce using hex
  set K : ℕ → ℝ := fun a => s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s)) with hKdef
  have hz : ∀ a, a + 2 ≤ j → (a : ℝ) / s ≤ 2 - 2 / s ∧ min ((a : ℝ) / s) 2 = (a : ℝ) / s := by
    intro a ha
    have h1 : (a : ℝ) + 2 ≤ 2 * s := by
      have : (a : ℝ) + 2 ≤ j := by exact_mod_cast ha
      linarith
    have h2 : (a : ℝ) / s ≤ 2 - 2 / s := by
      rw [div_le_iff₀ hs0, sub_mul, div_mul_cancel₀ _ hs0.ne']; linarith
    have h3 : 2 / s > 0 := by positivity
    exact ⟨h2, min_eq_left (by linarith)⟩
  have hcl' : ∀ a, a + 2 ≤ j → ((tc a).c.l : ℝ) ≤ (a : ℝ) / s ∧ (a : ℝ) / s ≤ (tc a).c.h := by
    intro a ha
    have h1 := htcl a
    have h2 := htch a
    rw [(hz a ha).2] at h1 h2
    exact ⟨h1, h2⟩
  have hK1 : ∀ a, a + 2 ≤ j → 1 < K a := by
    intro a ha
    exact (cellGood_sound (arec_goodCell hA (htcm a)) _ (hcl' a ha).1 (hcl' a ha).2).2.1 s
      (by rw [hS0]; push_cast; linarith) (by rw [hS0]; norm_num) (hz a ha).1
  have hcap0 : ∀ S : Finset E, S.card + 2 ≤ j →
      Capacity (topologyArray net (blockMu false net) u) S (K S.card) := by
    intro S hS
    have h := tcell_capacity (tc := ⟨(tc S.card).c, (tc S.card).k, false⟩) (htc _ (htcm S.card))
      net hbox hs0 u (by linarith) hu1 S (hcl' _ hS).1 (hcl' _ hS).2 0 le_rfl (Or.inl rfl)
      (by have := hK1 _ hS; simp only [zero_mul, sub_zero]; exact lt_trans one_pos this)
    simpa using h
  have hKc : ∀ a < j - 1, 1 ≤ K a ∧ ∃ cl ∈ A.cert.cells, (cl.l : ℝ) ≤ a / s ∧
      (a : ℝ) / s ≤ cl.h ∧ K a ≤ s * (cl.α + cl.β * (a / s)) := fun a ha =>
    ⟨(hK1 a (by omega)).le, (tc a).c, by rw [hcells]; exact List.mem_map.2 ⟨_, htcm a, rfl⟩,
      (hcl' a (by omega)).1, (hcl' a (by omega)).2, le_rfl⟩
  set t : ℝ := ((j - 1 : ℕ) : ℝ) / s with htdef
  have hscal := fun α hb => cert_scalar A.cert hcert hg hS0 hu0c hu1c s hs48 d j hdsR hj hjsR K hKc α hb
  by_cases hcase : ∃ pc ∈ A.cert.pieces, (pc.l : ℝ) ≤ t ∧ t ≤ pc.h ∧
      ∃ b ∈ A.bands, bandPiece b pc = true
  · -- the band of largest bonus among the bands of the pieces through `t`
    obtain ⟨b, hbF, hbmax⟩ := Finset.exists_max_image
      (A.bands.toFinset.filter (fun b => ∃ pc ∈ A.cert.pieces, (pc.l : ℝ) ≤ t ∧ t ≤ pc.h ∧
        bandPiece b pc = true)) (fun b => b.bonR t s⁻¹)
      (by
        obtain ⟨pc, hpc, h1, h2, b, hb, hbp⟩ := hcase
        exact ⟨b, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hb, pc, hpc, h1, h2, hbp⟩⟩)
    obtain ⟨hbm, pc0, hpc0, hpl, hph, hbp0⟩ := Finset.mem_filter.1 hbF
    have hb : b ∈ A.bands := List.mem_toFinset.1 hbm
    obtain ⟨hab, habL, habv, habw0, habw1, hlo4, hloT, hT2, hLlo, hwp, hwL, -, -, -, hkk, hsegs,
      hecell⟩ := bandOK_facts (hbands b hb)
    simp only [bandPiece, decide_eq_true_eq] at hbp0
    obtain ⟨hlo0, hhT0, -⟩ := hbp0
    have hLt : (A.L : ℝ) ≤ t := by
      have := qR hLlo.le; have := qR hlo0; linarith
    have htT : t ≤ b.Tc := hph.trans (qR hhT0)
    have hLTc : (A.L : ℝ) < b.Tc := by
      have h := (Rat.cast_lt (K := ℝ)).2 hLlo; have := qR hloT; linarith
    obtain ⟨-, -, -, -, -, hL0', hw1, hw0L, -⟩ := ABonus.ok_facts hab
    have hL0r : (0 : ℝ) < A.L := by exact_mod_cast hL0
    have hw1r : (0 : ℝ) ≤ b.w1 := by rw [← habw1]; exact_mod_cast hw1
    have hwpr : (0 : ℝ) ≤ b.wp := by exact_mod_cast hwp
    have hwLr : (0 : ℝ) ≤ b.w0 - (b.w1 + b.wp) * A.L := by exact_mod_cast hwL
    have hkkr : (1 : ℝ) < b.kk * 48 := by exact_mod_cast hkk
    set A₀ : ℕ := ⌊(A.L : ℝ) * s⌋₊ with hA₀
    have hA0L : (A₀ : ℝ) ≤ A.L * s := Nat.floor_le (by positivity)
    have hLA0 : (A.L : ℝ) * s < A₀ + 1 := Nat.lt_floor_add_one _
    have hA0j : A₀ + 2 ≤ j := by
      have h2 : (A₀ : ℝ) < ((j - 1 : ℕ) : ℝ) := by
        have hLt' : (A.L : ℝ) < t := by
          have h := (Rat.cast_lt (K := ℝ)).2 hLlo; linarith [qR hlo0]
        have : (A.L : ℝ) * s < t * s := mul_lt_mul_of_pos_right hLt' hs0
        rw [htdef, div_mul_cancel₀ _ hs0.ne'] at this
        linarith
      have h3 : A₀ < j - 1 := by exact_mod_cast h2
      omega
    have hzL : ∀ a ≤ A₀, (a : ℝ) / s ≤ A.L := by
      intro a ha
      rw [div_le_iff₀ hs0]
      have : (a : ℝ) ≤ A₀ := by exact_mod_cast ha
      linarith
    have hzeq : ∀ a : ℕ, (a : ℝ) * s⁻¹ = a / s := fun a => (div_eq_mul_inv _ _).symm
    -- the segment of each early depth
    have hseg : ∀ a, a ≤ A₀ → ∃ sg ∈ b.segs, sg.l ≤ (tc a).c.l ∧
        (∃ q, Prices.linesOne[(tc a).k]? = some q ∧ sg.τ ≤ (normP q).t) ∧
        sg.k ≤ (tc a).c.α + (tc a).c.β * (tc a).c.l ∧ sg.k ≤ (tc a).c.α + (tc a).c.β * (tc a).c.h ∧
        (tc a).c.α + (tc a).c.β * (tc a).c.l ≤ sg.u ∧ (tc a).c.α + (tc a).c.β * (tc a).c.h ≤ sg.u ∧
        b.kk ≤ (tc a).c.α + ((tc a).c.β - sg.τ) * (tc a).c.l ∧
        b.kk ≤ (tc a).c.α + ((tc a).c.β - sg.τ) * (tc a).c.h ∧
        (sg.jt = true → sg.Bm ≤ b.w0 - b.w1 * (tc a).c.h) := by
      intro a ha
      have hh : (tc a).c.h ≤ A.L := by
        have := htce a (by rw [(hz a (by omega)).2]; exact hzL a ha)
        exact_mod_cast this
      obtain ⟨q, hq, sg, hsg, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ecellOK_facts (hecell _ (htcm a) hh)
      exact ⟨sg, hsg, h1, ⟨q, hq, h2⟩, h3, h4, h5, h6, h7, h8, h9⟩
    choose! σ hσm hσl hσq hσk1 hσk2 hσM1 hσM2 hσkk1 hσkk2 hσBm using hseg
    have hσok : ∀ a ≤ A₀, segOK b A.L (σ a) = true := fun a ha => hsegs _ (hσm a ha)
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
    have hB0 : ∀ a ≤ A₀, (0 : ℝ) ≤ b.w0 - b.w1 * a / s := by
      intro a ha
      have h1 := mul_le_mul_of_nonneg_left (hzL a ha) hw1r
      have h3 : (b.w1 : ℝ) * (a : ℝ) / s = b.w1 * ((a : ℝ) / s) := mul_div_assoc _ _ _
      nlinarith [mul_nonneg hwpr hL0r.le]
    have hRes : ∀ a ≤ A₀, 0 ≤ ((b.w0 : ℝ) - b.w1 * a / s) * s - b.wp * a := by
      intro a ha
      have e1 : ((b.w0 : ℝ) - b.w1 * a / s) * s = b.w0 * s - b.w1 * a := by field_simp
      rw [e1]
      have h1 : (a : ℝ) ≤ A.L * s := le_trans (by exact_mod_cast ha) hA0L
      have h2 := mul_le_mul_of_nonneg_left h1 (add_nonneg hw1r hwpr)
      have h3 := mul_le_mul_of_nonneg_right hwLr hs0.le
      nlinarith
    have hline : ∀ a ≤ A₀, (b.kk : ℝ) * s ≤ K a - (σ a).τ * a := by
      intro a ha
      have hl := hcl' a (by omega)
      have k1 : (b.kk : ℝ) + 0 * (tc a).c.l ≤ (tc a).c.α + ((tc a).c.β - (σ a).τ) * (tc a).c.l := by
        have := qR (hσkk1 a ha); push_cast at this; linarith
      have k2 : (b.kk : ℝ) + 0 * (tc a).c.h ≤ (tc a).c.α + ((tc a).c.β - (σ a).τ) * (tc a).c.h := by
        have := qR (hσkk2 a ha); push_cast at this; linarith
      have hkz := affine_between k1 k2 hl.1 hl.2
      have hks := mul_le_mul_of_nonneg_left hkz hs0.le
      have e1 : s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s)) - (σ a).τ * a =
          s * ((tc a).c.α + ((tc a).c.β - (σ a).τ) * ((a : ℝ) / s)) := by field_simp; ring
      show (b.kk : ℝ) * s ≤ s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s)) - (σ a).τ * a
      rw [e1]; nlinarith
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
      exact tcell_capacity_row (htc _ (htcm S.card)) hq net hbox hs0 u (by linarith) hu1 S
        (hcl' _ (by omega)).1 (hcl' _ (by omega)).2 _ (qR hτq) (by linarith [hκ S hS])
    -- the tail budget
    have hD : ∀ a ≤ A₀, a + 2 ≤ j →
        betaSeq e (j - 1) A₀ s (a + 1) * s ≤ (σ a).U * ((j - 1 - a : ℕ) : ℝ) := by
      intro a ha haj
      obtain ⟨hl0, -, -, hU0, -, -, -, -, -, -, -, -, -, -, -, -, htok, hlast, htail, -⟩ :=
        segOK_facts (hσok a ha)
      have hbud := adaptive_budget (betaSeq e (j - 1) A₀ s) e b.ab.eR (j - 1) A₀ a s b.Tc A.L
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
      have hval : (∫ z in ((σ a).l : ℝ)..A.L, ((b.Tc : ℝ) - z) * b.ab.eR z) / (b.Tc - (σ a).l)
          ≤ (σ a).U := by
        rw [div_le_iff₀ hTl]
        have : ∫ z in ((σ a).l : ℝ)..A.L, ((b.Tc : ℝ) - z) * b.ab.eR z =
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
      b.w0 b.w1 b.wp (1 / 48) hs0 (by linarith) (by norm_num) hwpr
      (fun a ha => (hSG a ha).1) (fun a ha => (hSG a ha).2.1) (fun a ha => (hSG a ha).2.2.1)
      (fun a ha => (hSG a ha).2.2.2.1) (fun a ha => (hSG a ha).2.2.2.2.1)
      (fun a ha => (hSG a ha).2.2.2.2.2.1) (fun a ha => hτ0 a ha) hB0
      (fun a ha => by
        have h1 := (hSG a ha).2.2.2.2.2.2.2.2.2.2.1
        have h2 := mul_le_mul_of_nonneg_left (hl' a ha) hw1r
        have h3 : (b.w1 : ℝ) * (a : ℝ) / s = b.w1 * ((a : ℝ) / s) := mul_div_assoc _ _ _
        show (b.w0 : ℝ) - b.w1 * a / s ≤ (σ a).wb
        linarith)
      (fun a ha => by
        have hl := hcl' a (by omega)
        have m1 := qR (hσM1 a ha); have m2 := qR (hσM2 a ha)
        push_cast at m1 m2
        have hum := (hSG a ha).2.2.2.2.2.2.2.2.2.1
        have := (affine_upper m1 m2 hl.1 hl.2).trans hum
        show s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s)) ≤ s * (σ a).M
        exact mul_le_mul_of_nonneg_left this hs0.le)
      (fun a ha => by
        have hl := hcl' a (by omega)
        have k1 : ((σ a).k : ℝ) + 0 * (tc a).c.l ≤ (tc a).c.α + (tc a).c.β * (tc a).c.l := by
          have := qR (hσk1 a ha); push_cast at this; linarith
        have k2 : ((σ a).k : ℝ) + 0 * (tc a).c.h ≤ (tc a).c.α + (tc a).c.β * (tc a).c.h := by
          have := qR (hσk2 a ha); push_cast at this; linarith
        have hkz := affine_between k1 k2 hl.1 hl.2
        show ((σ a).k : ℝ) * s ≤ s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s))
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
            show ((σ a).Bm : ℝ) ≤ b.w0 - b.w1 * a / s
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
        show s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s)) ≤ s * (σ a).u
        exact mul_le_mul_of_nonneg_left this hs0.le)
      (fun a ha => (hHS a ha).trans (hSG a ha).2.2.2.2.2.2.2.2.1)
      hRes hκ hcap
      (fun S hS => band_reserve (hbands b hb) net hbox hrhi hs0 u hu0 hu1 S _ (by linarith [hκ S hS])
        (hcap S hS))
      hD (fun S _ hS => hK1 _ hS) (fun S _ hS => hcap0 S hS)
    -- the bonus
    have hsv : s⁻¹ ≤ (b.ab.v : ℝ) := by
      rw [habv]; push_cast; rw [one_div]; exact inv_anti₀ (by norm_num) hs48
    have hbs := ABonus.bonus_sound b.ab hab s hs0 hsv j A₀ hA0j (by rw [habL]; exact hLt)
      (by rw [habL, ← div_eq_mul_inv, div_le_iff₀ hs0]; exact hA0L)
      (by rw [habL, ← div_eq_mul_inv, le_div_iff₀ hs0]; exact hLA0.le)
    have hw0e : ((b.ab.w0 : ℚ) : ℝ) = b.w0 := by rw [habw0]
    have hw1e : ((b.ab.w1 : ℚ) : ℝ) = b.w1 := by rw [habw1]
    rw [hw0e, hw1e] at hbs
    set α0 := alphaSeq 1 (fun a => H a * ((b.w0 : ℝ) - b.w1 * a / s)) e (j - 1) A₀ s 0 with hα0
    have hαnn : 0 ≤ α0 := by
      rw [hα0]; unfold alphaSeq
      refine Finset.sum_nonneg fun i hi => ?_
      have hiA : i ≤ A₀ := by have := Finset.mem_Ico.1 hi; omega
      exact mul_nonneg (mul_nonneg zero_le_one (mul_nonneg (hH0 _) (hB0 i hiA)))
        (betaSeq_nonneg e (j - 1) A₀ s (fun k _ => he0 _) _)
    have hbs' : ((b.ab.A0 : ℝ) * t - b.ab.A1) + s⁻¹ * (b.ab.B1 - b.ab.B0 * t) ≤ α0 / s := hbs
    have hscal' := hscal α0 (fun pc hpc hl hh => by
      rcases Bool.or_eq_true _ _ ▸ hpcs pc hpc with h0 | hbd
      · simp only [zeroBonus, decide_eq_true_eq] at h0
        obtain ⟨a0, a1, b0, b1⟩ := h0
        rw [a0, a1, b0, b1]
        simp only [Rat.cast_zero, zero_mul, sub_self, mul_zero, add_zero]
        exact mul_nonneg hαnn (one_div_nonneg.2 hs0.le)
      · obtain ⟨i, hi, hip⟩ := List.any_eq_true.1 hbd
        have hip' := hip
        simp only [bandPiece, decide_eq_true_eq] at hip'
        obtain ⟨-, -, e0, e1, e2, e3⟩ := hip'
        have key : i.bonR t s⁻¹ ≤ b.bonR t s⁻¹ :=
          hbmax i (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, pc, hpc, hl, hh, hip⟩)
        simp only [ABand.bonR] at key
        rw [e0, e1, e2, e3, one_div]
        have := key.trans hbs'
        rw [div_eq_mul_inv] at this
        exact this)
    exact ⟨privEdges net, K, betaSeq e (j - 1) A₀ s,
      alphaSeq 1 (fun a => H a * ((b.w0 : ℝ) - b.w1 * a / s)) e (j - 1) A₀ s,
      fun a ha => (hK1 a ha).le, betaSeq_of_gt _ _ _ _ (by omega),
      alphaSeq_of_gt _ _ _ _ _ _ (by omega), hst, hscal'⟩
  · refine ⟨∅, K, fun _ => 0, fun _ => 0, fun a ha => (hK1 a ha).le, rfl, rfl, ?_, ?_⟩
    · intro S hS
      refine ⟨hK1 _ hS, le_rfl, K S.card, K S.card, 0, fun _ => 0, by linarith [hK1 _ hS],
        hcap0 S hS, le_rfl, zero_le_one, fun _ => le_rfl, ?_, hK1 _ hS, le_rfl, by simp, by simp,
        by simp [curvedGain]⟩
      intro e _
      simp [privInd]
    · have := hscal 0 (fun pc hpc hl hh => by
        rcases Bool.or_eq_true _ _ ▸ hpcs pc hpc with h0 | hbd
        · simp only [zeroBonus, decide_eq_true_eq] at h0
          obtain ⟨a0, a1, b0, b1⟩ := h0
          rw [a0, a1, b0, b1]; simp
        · exfalso
          obtain ⟨i, hi, hip⟩ := List.any_eq_true.1 hbd
          exact hcase ⟨pc, hpc, hl, hh, i, hi, hip⟩)
      simpa using this

end PoissonReserve.Paper1
