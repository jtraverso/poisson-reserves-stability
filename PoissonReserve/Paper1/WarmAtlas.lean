module

public import PoissonReserve.Paper1.WarmMain
public import PoissonReserve.Paper1.WindowSplit

/-!
# The warm atlas

A list of records and a covering tree.  The tree subdivides the density region
`b ∈ [0,3/4]`, `q ∈ [0,1/2]`, `r ∈ [0,2]` (`b` branch density, `q` reciprocal pairs per block,
`r` rank loss); a leaf names a record whose box contains the region, an `empty` leaf is a region
where the support constraints `r ≥ 2b - 1`, `r ≥ b + 2q - 1` fail.

`warm_of_atlas`: all records pass `recOK` and the tree covers ⟹ `WarmObligation paper1Target`.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open R019 R018

structure Reg where
  (b0 b1 q0 q1 r0 r1 : ℚ)

inductive CovTree
  | leaf (k : ℕ)
  | empty
  | split (axis : ℕ) (x : ℚ) (lo hi : CovTree)

def boxIn (R : WRec) (g : Reg) : Bool :=
  decide (R.b0 ≤ g.b0 ∧ g.b1 ≤ R.b1 ∧ R.q0 ≤ g.q0 ∧ g.q1 ≤ R.q1 ∧ R.rlo ≤ g.r0 ∧ g.r1 ≤ R.rhi)

def Reg.lo (g : Reg) (axis : ℕ) (x : ℚ) : Reg :=
  match axis with
  | 0 => { g with b1 := x }
  | 1 => { g with q1 := x }
  | _ => { g with r1 := x }

def Reg.hi (g : Reg) (axis : ℕ) (x : ℚ) : Reg :=
  match axis with
  | 0 => { g with b0 := x }
  | 1 => { g with q0 := x }
  | _ => { g with r0 := x }

def covOK (recs : List WRec) : Reg → CovTree → Bool
  | g, .empty => decide (g.r1 < 2 * g.b0 - 1 ∨ g.r1 < g.b0 + 2 * g.q0 - 1)
  | g, .leaf k => match recs[k]? with
    | none => false
    | some R => boxIn R g
  | g, .split axis x lo hi => covOK recs (g.lo axis x) lo && covOK recs (g.hi axis x) hi

def InReg (g : Reg) (b q r : ℝ) : Prop :=
  (g.b0 : ℝ) ≤ b ∧ b ≤ g.b1 ∧ (g.q0 : ℝ) ≤ q ∧ q ≤ g.q1 ∧ (g.r0 : ℝ) ≤ r ∧ r ≤ g.r1

theorem inReg_split (g : Reg) (axis : ℕ) (x : ℚ) {b q r : ℝ} (h : InReg g b q r) :
    InReg (g.lo axis x) b q r ∨ InReg (g.hi axis x) b q r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  match axis with
  | 0 =>
    rcases le_total b x with hx | hx
    · exact Or.inl ⟨h1, hx, h3, h4, h5, h6⟩
    · exact Or.inr ⟨hx, h2, h3, h4, h5, h6⟩
  | 1 =>
    rcases le_total q x with hx | hx
    · exact Or.inl ⟨h1, h2, h3, hx, h5, h6⟩
    · exact Or.inr ⟨h1, h2, hx, h4, h5, h6⟩
  | n + 2 =>
    rcases le_total r x with hx | hx
    · exact Or.inl ⟨h1, h2, h3, h4, h5, hx⟩
    · exact Or.inr ⟨h1, h2, h3, h4, hx, h6⟩

/-- **Soundness of the covering tree.** -/
theorem covOK_sound (recs : List WRec) :
    ∀ (t : CovTree) (g : Reg), covOK recs g t = true → ∀ b q r : ℝ, InReg g b q r →
      2 * b - 1 ≤ r → b + 2 * q - 1 ≤ r →
      ∃ R ∈ recs, (R.b0 : ℝ) ≤ b ∧ b ≤ R.b1 ∧ (R.q0 : ℝ) ≤ q ∧ q ≤ R.q1 ∧
        (R.rlo : ℝ) ≤ r ∧ r ≤ R.rhi
  | .empty, g, h, b, q, r, hg, h1, h2 => by
    simp only [covOK, decide_eq_true_eq] at h
    obtain ⟨hb0, -, hq0, -, -, hr1⟩ := hg
    exfalso
    rcases h with h | h
    · have : ((g.r1 : ℚ) : ℝ) < ((2 * g.b0 - 1 : ℚ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    · have : ((g.r1 : ℚ) : ℝ) < ((g.b0 + 2 * g.q0 - 1 : ℚ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
  | .leaf k, g, h, b, q, r, hg, _, _ => by
    simp only [covOK] at h
    split at h
    · simp at h
    · rename_i R hR
      simp only [boxIn, decide_eq_true_eq] at h
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
      refine ⟨R, List.mem_of_getElem? hR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact le_trans (by exact_mod_cast e1) h1
      · exact le_trans h2 (by exact_mod_cast e2)
      · exact le_trans (by exact_mod_cast e3) h3
      · exact le_trans h4 (by exact_mod_cast e4)
      · exact le_trans (by exact_mod_cast e5) h5
      · exact le_trans h6 (by exact_mod_cast e6)
  | .split axis x lo hi, g, h, b, q, r, hg, h1, h2 => by
    simp only [covOK, Bool.and_eq_true] at h
    rcases inReg_split g axis x hg with hg' | hg'
    · exact covOK_sound recs lo _ h.1 b q r hg' h1 h2
    · exact covOK_sound recs hi _ h.2 b q r hg' h1 h2

def regAll : Reg := ⟨0, 3 / 4, 0, 1 / 2, 0, 2⟩

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- The densities of a network lie in the support region. -/
theorem net_inReg (net : RedirectionIncidence E B) (hs : 0 < (Fintype.card B : ℝ)) :
    InReg regAll (bDen net) (qDen net) (rDen net) ∧ 2 * bDen net - 1 ≤ rDen net ∧
      bDen net + 2 * qDen net - 1 ≤ rDen net := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := support_domain net
  have h1' : 4 * ((branchBlocks net).card : ℝ) ≤ 3 * Fintype.card B := by exact_mod_cast h1
  have h2' : ((reciprocalBlocks net).card : ℝ) ≤ Fintype.card B := by exact_mod_cast h2
  have h3' : (Fintype.card E : ℝ) ≤ 2 * Fintype.card B := by exact_mod_cast h3
  have h4' : (Fintype.card E : ℝ) + 2 * (branchBlocks net).card ≤ 3 * Fintype.card B := by
    exact_mod_cast h4
  have h5' : (Fintype.card E : ℝ) + (branchBlocks net).card + (reciprocalBlocks net).card ≤
      3 * Fintype.card B := by exact_mod_cast h5
  have hE0 : (0 : ℝ) ≤ Fintype.card E := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (branchBlocks net).card := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (reciprocalBlocks net).card := Nat.cast_nonneg _
  set s : ℝ := (Fintype.card B : ℝ)
  simp only [InReg, regAll, bDen, qDen, rDen]
  push_cast
  refine ⟨⟨by positivity, ?_, by positivity, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hs]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · apply div_nonneg <;> linarith
  · rw [div_le_iff₀ hs]; linarith
  · have e : 2 * (((branchBlocks net).card : ℝ) / s) - 1 =
        (2 * (branchBlocks net).card - s) / s := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hs]; linarith
  · have e : ((branchBlocks net).card : ℝ) / s + 2 * (((reciprocalBlocks net).card : ℝ) / (2 * s))
        - 1 = ((branchBlocks net).card + (reciprocalBlocks net).card - s) / s := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hs]; linarith

/-- **The warm window from an atlas.** -/
theorem warm_of_atlas.{u} (recs : List WRec) (hall : recs.all recOK = true) (t : CovTree)
    (hcov : covOK recs regAll t = true) : WarmObligation.{u} paper1Target := by
  intro E B _ _ _ _ net d j hs _ hds hj hjs _ u hu0 hu1
  have hs0 : 0 < (Fintype.card B : ℝ) := by
    have : (48 : ℝ) ≤ Fintype.card B := by exact_mod_cast hs
    linarith
  obtain ⟨hreg, hc1, hc2⟩ := net_inReg net hs0
  obtain ⟨R, hR, e1, e2, e3, e4, e5, e6⟩ :=
    covOK_sound recs t regAll hcov _ _ _ hreg hc1 hc2
  have hok : recOK R = true := List.all_eq_true.1 hall R hR
  exact warm_record hok net ⟨e3, e4, e1, e2, e5⟩ e6 d j hs hds hj hjs u hu0 hu1

end PoissonReserve.Paper1
