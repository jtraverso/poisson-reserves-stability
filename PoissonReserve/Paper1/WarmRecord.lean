module

public import PoissonReserve.Paper1.WarmLemmas

/-!
# A record of the warm window and its checker

A record fixes a density box `B/s ∈ [b₀,b₁]`, `Q/s ∈ [q₀,q₁]` (`Q` reciprocal pairs, `2Q` the
reciprocal blocks), a rank interval `Δ/s ∈ [r_lo, r_hi]` (`Δ = 2s - r`), a profile certificate whose
cells carry a certified price (index in `Prices.linesOne`), and, for weighted records, the credit
schedule (`BonusCert`) and the affine reserve (`sibling_reserve` or `sibling_reserve0`).

`tcellOK`: the cell line dominates the price line on the box (early cells: with private credit
`τ(l)`, the line bound `k ≤ K/s - τ z` and `d(l) K² ≤ s²`). `recOK` collects all checks.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1
open R019 R018

structure TCell where
  (c : Cell) (k : ℕ) (early : Bool)

structure WRec where
  (cert : Cert)
  (tcells : List TCell)
  (b0 b1 q0 q1 rlo rhi : ℚ)
  (weighted : Bool)
  (bc : BonusCert)
  (sib : Bool)
  (k : ℚ)

/-- Price coefficients per block, `1/D²` units removed. -/
structure NP where
  (d u w qh vB t : ℚ)

def normP (q : ℕ × PriceR ℤ) : NP :=
  let D2 : ℚ := (q.1 : ℚ) ^ 2
  ⟨q.2.d / D2, q.2.u / D2, q.2.w / D2, q.2.qh / D2, q.2.vB / D2, q.2.t / D2⟩

def qmax (a b : ℚ) : ℚ := if a ≤ b then b else a

theorem qmax_cast (a b : ℚ) : ((qmax a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold qmax
  split_ifs with h
  · rw [max_eq_right (by exact_mod_cast h)]
  · rw [max_eq_left (by push Not at h; exact_mod_cast h.le)]

/-- Intercept of a price line on the box, at rank loss `≥ r_lo`. -/
def boxI (R : WRec) (np : NP) : ℚ :=
  np.d + 2 * np.w - np.w * R.rlo + qmax (2 * np.qh * R.q0) (2 * np.qh * R.q1) +
    qmax (np.vB * R.b0) (np.vB * R.b1)

def tcellOK (R : WRec) (tc : TCell) : Bool :=
  match Prices.linesOne[tc.k]? with
  | none => false
  | some q =>
    let np := normP q
    let I := boxI R np
    let sl := np.u - np.w
    let c := tc.c
    decide (0 ≤ np.w) && decide (0 ≤ np.t) &&
    decide (I + sl * c.l ≤ c.α + c.β * c.l) && decide (I + sl * c.h ≤ c.α + c.β * c.h) &&
    (if tc.early then
      let τl := stepQ R.bc.τ0 R.bc.τc c.l
      let dl := stepQ R.bc.d0 R.bc.dc c.l
      let M := max (c.α + c.β * c.l) (c.α + c.β * c.h)
      R.weighted && decide (c.h ≤ R.bc.L) && decide (τl ≤ np.t) &&
      decide (0 < c.α + c.β * c.l) && decide (0 < c.α + c.β * c.h) &&
      decide (R.k ≤ c.α + (c.β - τl) * c.l) && decide (R.k ≤ c.α + (c.β - τl) * c.h) &&
      decide (dl * M ^ 2 ≤ 1)
    else (!R.weighted || decide (R.bc.L ≤ c.l)))

/-! ## Capacity of a cell -/

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- Normalised densities of a network. -/
def qDen (net : RedirectionIncidence E B) : ℝ :=
  ((reciprocalBlocks net).card : ℝ) / (2 * Fintype.card B)
def bDen (net : RedirectionIncidence E B) : ℝ :=
  ((branchBlocks net).card : ℝ) / Fintype.card B
def rDen (net : RedirectionIncidence E B) : ℝ :=
  (2 * (Fintype.card B : ℝ) - Fintype.card E) / Fintype.card B

/-- Box hypotheses for the lines. -/
def InBox (R : WRec) (net : RedirectionIncidence E B) : Prop :=
  (R.q0 : ℝ) ≤ qDen net ∧ qDen net ≤ R.q1 ∧ (R.b0 : ℝ) ≤ bDen net ∧ bDen net ≤ R.b1 ∧
    (R.rlo : ℝ) ≤ rDen net

theorem affine_between {α β I sl l h z : ℝ} (hl : I + sl * l ≤ α + β * l) (hh : I + sl * h ≤ α + β * h)
    (hlz : l ≤ z) (hzh : z ≤ h) : I + sl * z ≤ α + β * z := by
  rcases eq_or_lt_of_le (hlz.trans hzh) with heq | hlt
  · have : z = l := by linarith
    subst this; exact hl
  · have hθ : z = l + (z - l) / (h - l) * (h - l) := by field_simp; ring
    set θ := (z - l) / (h - l) with hθd
    have h0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have h1 : θ ≤ 1 := by rw [hθd, div_le_one (by linarith)]; linarith
    have e1 : I + sl * z = (1 - θ) * (I + sl * l) + θ * (I + sl * h) := by rw [hθ]; ring
    have e2 : α + β * z = (1 - θ) * (α + β * l) + θ * (α + β * h) := by rw [hθ]; ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 1 - θ),
      mul_le_mul_of_nonneg_left hh h0]

theorem qcast_max (a b : ℚ) : ((max a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
  · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]

/-- The price of a good cell and its line bound. -/
theorem tcell_price {R : WRec} {tc : TCell} (h : tcellOK R tc = true) :
    ∃ q ∈ Prices.linesOne, 0 ≤ (normP q).w ∧ 0 ≤ (normP q).t ∧
      boxI R (normP q) + ((normP q).u - (normP q).w) * tc.c.l ≤ tc.c.α + tc.c.β * tc.c.l ∧
      boxI R (normP q) + ((normP q).u - (normP q).w) * tc.c.h ≤ tc.c.α + tc.c.β * tc.c.h ∧
      (tc.early = true → stepQ R.bc.τ0 R.bc.τc tc.c.l ≤ (normP q).t) := by
  unfold tcellOK at h
  split at h
  · simp at h
  · rename_i q hq
    refine ⟨q, List.mem_of_getElem? hq, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hw, ht⟩, hl⟩, hh⟩, he⟩ := h
    refine ⟨hw, ht, hl, hh, fun hearly => ?_⟩
    simp only [hearly, ite_true, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.1.1.1.1.1.2

theorem normP_real (q : ℕ × PriceR ℤ) :
    (q.2.real q.1).d = ((normP q).d : ℝ) ∧ (q.2.real q.1).u = ((normP q).u : ℝ) ∧
    (q.2.real q.1).w = ((normP q).w : ℝ) ∧ (q.2.real q.1).qh = ((normP q).qh : ℝ) ∧
    (q.2.real q.1).vB = ((normP q).vB : ℝ) ∧ (q.2.real q.1).t = ((normP q).t : ℝ) := by
  simp only [PriceR.real, normP]
  push_cast
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Capacity of a cell** on the box, at any time `u ∈ [0,1]` and any credit `τ' ≤ t`. -/
theorem tcell_capacity {R : WRec} {tc : TCell} (htc : tcellOK R tc = true)
    (net : RedirectionIncidence E B) (hbox : InBox R net) (hs : 0 < (Fintype.card B : ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (A : Finset E)
    (hz0 : (tc.c.l : ℝ) ≤ (A.card : ℝ) / Fintype.card B)
    (hz1 : (A.card : ℝ) / Fintype.card B ≤ tc.c.h)
    (τ' : ℝ) (hτ' : 0 ≤ τ')
    (hτt : τ' = 0 ∨ (tc.early = true ∧ τ' ≤ stepQ R.bc.τ0 R.bc.τc tc.c.l))
    (hK : 0 < (Fintype.card B : ℝ) * (tc.c.α + tc.c.β * ((A.card : ℝ) / Fintype.card B)) -
      τ' * ((A ∩ privEdges net).card : ℝ)) :
    Capacity (topologyArray net (blockMu false net) u) A
      ((Fintype.card B : ℝ) * (tc.c.α + tc.c.β * ((A.card : ℝ) / Fintype.card B)) -
        τ' * ((A ∩ privEdges net).card : ℝ)) := by
  obtain ⟨q, hq, hw, ht, hl, hh, hearly⟩ := tcell_price htc
  have hτq : τ' ≤ ((normP q).t : ℝ) := by
    rcases hτt with h0 | ⟨he, hle⟩
    · rw [h0]; exact_mod_cast ht
    · exact hle.trans (by exact_mod_cast hearly he)
  obtain ⟨hq0, hq1, hb0, hb1, hr⟩ := hbox
  obtain ⟨ed, eu, ew, eqh, evB, et⟩ := normP_real q
  have hlv := lineValue_le_rank net (q.2.real q.1) A (by rw [ew]; exact_mod_cast hw) hs
    hq0 hq1 hb0 hb1 hr
  rw [ed, eu, ew, eqh, evB, et] at hlv
  set z : ℝ := (A.card : ℝ) / Fintype.card B
  have hI : ((boxI R (normP q) : ℚ) : ℝ) + (((normP q).u - (normP q).w : ℚ) : ℝ) * z ≤
      tc.c.α + tc.c.β * z := by
    refine affine_between (l := tc.c.l) (h := tc.c.h) ?_ ?_ hz0 hz1
    · exact_mod_cast hl
    · exact_mod_cast hh
  have hbox' : ((boxI R (normP q) : ℚ) : ℝ) = ((normP q).d : ℝ) + 2 * ((normP q).w : ℝ) -
      ((normP q).w : ℝ) * (R.rlo : ℝ) +
      max (2 * ((normP q).qh : ℝ) * (R.q0 : ℝ)) (2 * ((normP q).qh : ℝ) * (R.q1 : ℝ)) +
      max (((normP q).vB : ℝ) * (R.b0 : ℝ)) (((normP q).vB : ℝ) * (R.b1 : ℝ)) := by
    simp only [boxI, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, qmax_cast, Rat.cast_ofNat]
  have hp0 : (0 : ℝ) ≤ ((A ∩ privEdges net).card : ℝ) := Nat.cast_nonneg _
  have hτp : τ' * ((A ∩ privEdges net).card : ℝ) ≤ ((normP q).t : ℝ) * ((A ∩ privEdges net).card : ℝ) :=
    mul_le_mul_of_nonneg_right hτq hp0
  refine capacity_linesOne net u hu0 hu1 q hq A _ hK (hlv.trans ?_)
  have h1 := mul_le_mul_of_nonneg_left hI hs.le
  push_cast at h1
  rw [hbox'] at h1
  linarith

end PoissonReserve.Paper1
