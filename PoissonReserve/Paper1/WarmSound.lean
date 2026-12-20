module

public import PoissonReserve.Paper1.WarmRecord
public import PoissonReserve.Paper1.ProfileFast

/-!
# Soundness of a warm-window record

`recOK R`: the profile certificate passes `certOK` at `g = 18351/200000`, `S₀ = 48`, with the bank
constants of `S₀ = 48`; every cell carries a good certified price (`tcellOK`); the piece bonuses
are those of the credit schedule (weighted records, `t ≥ 1/4`) or zero; for weighted records the
schedule, the reserve coefficients and the line bound `k` pass `weightedOK`.

`warm_record`: for every redirection network whose densities lie in the box, every degree and
every auxiliary time `49/50 ≤ u ≤ 1`, the obligation of `WarmObligation` holds.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1
open R019 R018

/-- Reserve constants `(c₀, 8σ, X, Y, Z)` of `sibling_reserve` (`sib`) or `sibling_reserve0`. -/
def resConst (sib : Bool) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  let c : ℚ := 3 / 25
  let K : ℚ := 1008 / 14725
  let Kp : ℚ := 1488 / 14425
  let σ : ℚ := if sib then 18600 / 319081 else 0
  (2 + 4 * c + 2 * Kp - 2 * σ, 8 * σ, 7 + 34 * c + 23 * K + 35 * (Kp - K) + 47 * σ,
    1 + 14 * c + 9 * K + 13 * (Kp - K) + 17 * σ, 2 - 4 * c - 2 * Kp - 6 * σ)

def U0q : ℚ := (197 / 528) / (167 / 48) ^ 2 + (10 / 9) / (48 * (167 / 48) ^ 3)
def U1q : ℚ := (115 / 72) / (167 / 48) ^ 3

def cellEq (a b : Cell) : Bool :=
  decide (a.l = b.l ∧ a.h = b.h ∧ a.r = b.r ∧ a.α = b.α ∧ a.β = b.β)

theorem cellEq_eq {a b : Cell} (h : cellEq a b = true) : a = b := by
  simp only [cellEq, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases a; cases b; simp_all

def cellsEq : List Cell → List Cell → Bool
  | [], [] => true
  | a :: as, b :: bs => cellEq a b && cellsEq as bs
  | _, _ => false

theorem cellsEq_eq : ∀ {as bs : List Cell}, cellsEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [cellsEq, Bool.and_eq_true] at h
    rw [cellEq_eq h.1, cellsEq_eq h.2]
  | [], _ :: _, h => by simp [cellsEq] at h
  | _ :: _, [], h => by simp [cellsEq] at h

def zeroBonus (pc : Piece) : Bool := decide (pc.A0 = 0 ∧ pc.A1 = 0 ∧ pc.B0 = 0 ∧ pc.B1 = 0)

def pieceBonusOK (R : WRec) (pc : Piece) : Bool :=
  if R.weighted then (decide (pc.h ≤ 1 / 4) && zeroBonus pc) ||
    (decide (1 / 4 ≤ pc.l) &&
      decide (pc.A0 = R.bc.A0 ∧ pc.A1 = R.bc.A1 ∧ pc.B0 = R.bc.B0 ∧ pc.B1 = R.bc.B1))
  else zeroBonus pc

def weightedOK (R : WRec) : Bool :=
  bonusOK R.bc && decide (0 < R.bc.L) && decide (R.bc.L < 1 / 4) && decide (R.bc.v = 1 / 48) &&
  decide (0 < R.bc.f) && decide (0 ≤ R.bc.w0) &&
  decide (0 ≤ R.k - 2 * R.bc.E * R.bc.w0 - 2 * R.bc.f) &&
  decide (1 ≤ (R.k - 2 * R.bc.E * R.bc.w0 - 2 * R.bc.f) * 48) &&
  decide (0 ≤ R.bc.w0 - (R.bc.w1 + R.bc.wp) * R.bc.L) &&
  decide (R.bc.w0 ≤ (resConst R.sib).1 + (resConst R.sib).2.1 * R.b0 -
    (resConst R.sib).2.2.1 * R.rhi) &&
  decide ((resConst R.sib).2.2.2.1 ≤ R.bc.w1) && decide ((resConst R.sib).2.2.2.2 ≤ R.bc.wp) &&
  R.tcells.any (fun tc => tc.early && decide (tc.c.h = R.bc.L))

def recOK (R : WRec) : Bool :=
  certOK R.cert && cellsEq R.cert.cells (R.tcells.map TCell.c) &&
  decide (R.cert.g = 18351 / 200000) && decide (R.cert.S0 = 48) &&
  decide (R.cert.u0 = U0q) && decide (R.cert.u1 = U1q) &&
  R.tcells.all (tcellOK R) && R.cert.pieces.all (pieceBonusOK R) &&
  (!R.weighted || weightedOK R)

theorem recOK_facts {R : WRec} (h : recOK R = true) :
    certOK R.cert = true ∧ R.cert.cells = R.tcells.map TCell.c ∧ R.cert.g = 18351 / 200000 ∧
    R.cert.S0 = 48 ∧ R.cert.u0 = U0q ∧ R.cert.u1 = U1q ∧ (∀ tc ∈ R.tcells, tcellOK R tc = true) ∧
    (∀ pc ∈ R.cert.pieces, pieceBonusOK R pc = true) ∧ (R.weighted = true → weightedOK R = true) := by
  simp only [recOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, cellsEq_eq h2, h3, h4, h5, h6, h7, h8, fun hw => ?_⟩
  rcases h9 with h9 | h9
  · rw [hw] at h9; exact absurd h9 (by decide)
  · exact h9

/-! ## The scalar inequality -/

theorem cert_scalar (c : Cert) (hcert : certOK c = true) (hg : c.g = 18351 / 200000)
    (hS0 : c.S0 = 48) (hu0 : c.u0 = U0q) (hu1 : c.u1 = U1q) (s : ℝ) (hs48 : 48 ≤ s) (d j : ℕ)
    (hds : 7 * s ≤ 2 * d + 2) (hj : 2 ≤ j) (hjs : (j : ℝ) ≤ 2 * s) (K : ℕ → ℝ)
    (hK : ∀ a < j - 1, 1 ≤ K a ∧ ∃ cl ∈ c.cells, (cl.l : ℝ) ≤ a / s ∧ (a : ℝ) / s ≤ cl.h ∧
      K a ≤ s * (cl.α + cl.β * (a / s)))
    (α : ℝ) (hbonus : ∀ pc ∈ c.pieces, (pc.l : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / s →
      ((j - 1 : ℕ) : ℝ) / s ≤ pc.h →
      ((pc.A0 : ℝ) * (((j - 1 : ℕ) : ℝ) / s) - pc.A1) + (1 / s) * (pc.B1 - pc.B0 * (((j - 1 : ℕ) : ℝ) / s))
        ≤ α * (1 / s)) :
    ((1 - bankLoss d j) ^ j)⁻¹ * (uniformProduct K j 0 * Real.exp (-α)) ≤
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
      ((c.u0 : ℝ) + c.u1 * (((j - 1 : ℕ) : ℝ) / s)) := by
    rw [hcast, hu0, hu1]
    have e0 : ((U0q : ℚ) : ℝ) = (197 / 528) / ((7 * 48 - 2) / (2 * 48)) ^ 2 +
        (10 / 9) / (48 * ((7 * 48 - 2) / (2 * 48)) ^ 3) := by
      simp only [U0q]; push_cast; norm_num
    have e1 : ((U1q : ℚ) : ℝ) = (115 / 72) / ((7 * 48 - 2) / (2 * 48)) ^ 3 := by
      simp only [U1q]; push_cast; norm_num
    rw [e0, e1]; linarith
  have hsound := cert_sound c hcert s (by rw [hS0]; push_cast; linarith) (j - 1) hj1 hnR K
    hK α hbonus (bankLoss d j) hblank hA
  have hg' : ((c.g : ℚ) : ℝ) = paper1Target := by
    rw [hg]; simp only [paper1Target]; push_cast; norm_num
  rw [hjn, hg'] at hsound
  simpa using hsound


theorem rec_scalar {R : WRec} (hR : recOK R = true) (s : ℝ) (hs48 : 48 ≤ s) (d j : ℕ)
    (hds : 7 * s ≤ 2 * d + 2) (hj : 2 ≤ j) (hjs : (j : ℝ) ≤ 2 * s) (K : ℕ → ℝ)
    (hK : ∀ a < j - 1, 1 ≤ K a ∧ ∃ cl ∈ R.cert.cells, (cl.l : ℝ) ≤ a / s ∧ (a : ℝ) / s ≤ cl.h ∧
      K a ≤ s * (cl.α + cl.β * (a / s)))
    (α : ℝ) (hbonus : ∀ pc ∈ R.cert.pieces, (pc.l : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / s →
      ((j - 1 : ℕ) : ℝ) / s ≤ pc.h →
      ((pc.A0 : ℝ) * (((j - 1 : ℕ) : ℝ) / s) - pc.A1) + (1 / s) * (pc.B1 - pc.B0 * (((j - 1 : ℕ) : ℝ) / s))
        ≤ α * (1 / s)) :
    ((1 - bankLoss d j) ^ j)⁻¹ * (uniformProduct K j 0 * Real.exp (-α)) ≤
      degreeProfile (paper1Target / s) j := by
  obtain ⟨hcert, -, hg, hS0, hu0, hu1, -⟩ := recOK_facts hR
  exact cert_scalar R.cert hcert hg hS0 hu0 hu1 s hs48 d j hds hj hjs K hK α hbonus

end PoissonReserve.Paper1
