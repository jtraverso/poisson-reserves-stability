module

public import PoissonReserve.Paper1.ReaderGlue

/-!
# P5: the reader's walk over the pieces of `[0, 2]`

A piece `[l, h]` carries the number `k` of passed hinges and its bonus coefficients.
`pieceOK` checks the side conditions and the three polynomials with `certRec`;
`pieceOK_sound` gives `G(x, t) ≥ 0` for `t` in the piece and `0 ≤ x ≤ min(t, u)`.
`walkOK` checks that the pieces tile `[0, 2]`; `walkOK_sound` gives for every `t ∈ [0, 2]` a piece
whose passed and future hinges are correct at `t`.
-/

@[expose] public section


namespace PoissonReserve.Paper1

structure Piece where
  (l h : ℚ) (k : ℕ) (A0 A1 B0 B1 : ℚ)

/-- Common data of one profile. -/
structure Prof where
  (A B : ℚ) (hs : List (ℚ × ℚ)) (err C u0 u1 u : ℚ)

def Prof.P (pr : Prof) (pc : Piece) : List (ℚ × ℚ) := pr.hs.take pc.k
def Prof.Q (pr : Prof) (pc : Piece) : List (ℚ × ℚ) := pr.hs.drop pc.k

def Prof.I (pr : Prof) (pc : Piece) : List ℚ := Ipoly pr.A pr.B (pr.P pc)

def pieceOK (f : ℕ) (pr : Prof) (pc : Piece) : Bool :=
  decide (pc.l < pc.h) && decide (0 ≤ pc.l) && decide (pc.h ≤ 2) &&
  (pr.P pc).all (fun p => decide (p.2 ≤ pc.l)) && (pr.Q pc).all (fun p => decide (pc.h ≤ p.2)) &&
  decide (0 ≤ pc.B1) && decide (pc.B0 + pr.err ≤ pr.A / 2) && decide (0 ≤ pr.err) &&
  decide (0 ≤ pr.C) && decide (0 ≤ pr.u0) && decide (0 ≤ pr.u1) && decide (0 < pr.u) &&
  certRec f (integralP (pr.I pc) pc.A0 pc.A1) pc.l pc.h &&
  (if pc.l < pr.u then
    certRec f (tailTP (pr.I pc) pr.A (interOf pr.A (pr.P pc)) (slopeOf pr.B (pr.P pc)) pr.err
      (negOf (pr.P pc)) (momOf (pr.P pc)) pc.A0 pc.A1 pc.B0 pc.B1 pr.C pr.u0 pr.u1)
      pc.l (min pc.h pr.u) else true) &&
  (if pr.u < pc.h then
    certRec f (tailUP (pr.I pc) pr.A (interOf pr.A (pr.P pc)) (slopeOf pr.B (pr.P pc)) pr.err
      (negOf (pr.P pc)) (momOf (pr.P pc)) pc.A0 pc.A1 pc.B0 pc.B1 pr.C pr.u0 pr.u1 pr.u)
      (max pc.l pr.u) pc.h else true)

/-- The slack of a piece at `(x, t)`. -/
noncomputable def pieceG (pr : Prof) (pc : Piece) (x t : ℝ) : ℝ :=
  slackG (evalP (pr.I pc) t) pr.A (interOf pr.A (pr.P pc)) (slopeOf pr.B (pr.P pc)) pr.err
    (negOf (pr.P pc)) (momOf (pr.P pc)) pc.A0 pc.A1 pc.B0 pc.B1 pr.C pr.u0 pr.u1 x t

theorem pieceOK_facts {f : ℕ} {pr : Prof} {pc : Piece} (hc : pieceOK f pr pc = true) :
    pc.l < pc.h ∧ 0 ≤ pc.l ∧ pc.h ≤ 2 ∧ (∀ p ∈ pr.P pc, p.2 ≤ pc.l) ∧
      (∀ p ∈ pr.Q pc, pc.h ≤ p.2) := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hc
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hc
  exact ⟨c1, c2, c3, c4, c5⟩

theorem pieceOK_sound {f : ℕ} {pr : Prof} {pc : Piece} (hc : pieceOK f pr pc = true)
    (t : ℝ) (hlt : (pc.l : ℝ) ≤ t) (hth : t ≤ pc.h) (x : ℝ) (hx0 : 0 ≤ x) (hxt : x ≤ t)
    (hxu : x ≤ pr.u) : 0 ≤ pieceG pr pc x t := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hc
  obtain ⟨hlh, hl0, hh2, -, -, hB1, hAe, herr, hC, hu0, hu1, hu, hint, htT, htU⟩ := hc
  have hlh' : (pc.l : ℝ) ≤ pc.h := by exact_mod_cast hlh.le
  have ht0 : 0 ≤ t := le_trans (by exact_mod_cast hl0) hlt
  have ht2 : t ≤ 2 := hth.trans (by exact_mod_cast hh2)
  have hI := certRec_sound f hint hlh.le t hlt hth
  rw [integralP_eval] at hI
  -- the endpoint `m = min(t, u)`
  have hm : ∃ m : ℝ, x ≤ m ∧ 0 ≤ pieceG pr pc m t := by
    rcases lt_or_ge t (pr.u : ℝ) with htu | htu
    · have hlu : pc.l < pr.u := by exact_mod_cast (lt_of_le_of_lt hlt htu)
      rw [if_pos hlu] at htT
      have hmin : ((min pc.h pr.u : ℚ) : ℝ) = min (pc.h : ℝ) pr.u := by push_cast; rfl
      have := certRec_sound f htT (le_min hlh.le hlu.le) t hlt
        (by rw [hmin]; exact le_min hth htu.le)
      rw [tailTP_eval] at this
      exact ⟨t, hxt, this⟩
    · have huh : pr.u < pc.h ∨ (pr.u : ℝ) = pc.h := by
        rcases lt_or_eq_of_le (htu.trans hth) with h | h
        · left; exact_mod_cast h
        · right; exact h
      rcases huh with huh | huh
      · rw [if_pos huh] at htU
        have hmax : ((max pc.l pr.u : ℚ) : ℝ) = max (pc.l : ℝ) pr.u := by push_cast; rfl
        have := certRec_sound f htU (max_le hlh.le huh.le) t
          (by rw [hmax]; exact max_le hlt htu) hth
        rw [tailUP_eval] at this
        exact ⟨pr.u, hxu, this⟩
      · -- `t = u = h`: use `tail_t` at its right end
        have ht : t = pr.u := le_antisymm (huh ▸ hth) htu
        have hlu : pc.l < pr.u := by
          have : (pc.l : ℝ) < pr.u := by rw [huh]; exact_mod_cast hlh
          exact_mod_cast this
        rw [if_pos hlu] at htT
        have hmin : ((min pc.h pr.u : ℚ) : ℝ) = min (pc.h : ℝ) pr.u := by push_cast; rfl
        have := certRec_sound f htT (le_min hlh.le hlu.le) t hlt
          (by rw [hmin]; exact le_min hth ht.le)
        rw [tailTP_eval] at this
        exact ⟨t, hxt, this⟩
  obtain ⟨m, hxm, hGm⟩ := hm
  exact slack_all_x ht0 ht2 (by exact_mod_cast hB1) (by exact_mod_cast hAe)
    (by exact_mod_cast herr) (by
      have : (0 : ℚ) ≤ negOf (pr.P pc) := List.sum_nonneg fun y hy => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
        split_ifs with h
        · linarith
        · exact le_refl _
      exact_mod_cast this)
    (by exact_mod_cast hC) (by exact_mod_cast hu0) (by exact_mod_cast hu1) hI hGm hx0 hxm

/-! ## Tiling `[0, 2]` -/

/-- Pieces tile `[s, 2]`, the last one has no future hinge. -/
def walkFrom (f : ℕ) (pr : Prof) : ℚ → List Piece → Bool
  | _, [] => false
  | s, [pc] => decide (pc.l = s) && decide (pc.h = 2) && (pr.Q pc).isEmpty && pieceOK f pr pc
  | s, pc :: rest => decide (pc.l = s) && pieceOK f pr pc && walkFrom f pr pc.h rest

def walkOK (f : ℕ) (pr : Prof) (ps : List Piece) : Bool := walkFrom f pr 0 ps

theorem walkFrom_sound (f : ℕ) (pr : Prof) : ∀ (ps : List Piece) (s : ℚ),
    walkFrom f pr s ps = true → ∀ t : ℝ, (s : ℝ) ≤ t → t ≤ 2 →
      ∃ pc ∈ ps, pieceOK f pr pc = true ∧ (pc.l : ℝ) ≤ t ∧ t ≤ pc.h ∧
        (∀ p ∈ pr.P pc, (p.2 : ℝ) ≤ t) ∧ (∀ p ∈ pr.Q pc, t < (p.2 : ℝ))
  | [], s, h => by simp [walkFrom] at h
  | [pc], s, h => by
    intro t hst ht2
    simp only [walkFrom, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hl, hh⟩, hQ⟩, hok⟩ := h
    obtain ⟨_, _, _, hP, _⟩ := pieceOK_facts hok
    refine ⟨pc, by simp, hok, by rw [hl]; exact hst, by rw [hh]; exact_mod_cast ht2,
      fun p hp => ?_, by rw [hQ]; simp⟩
    have := hP p hp
    have : (p.2 : ℝ) ≤ pc.l := by exact_mod_cast this
    rw [hl] at this; linarith
  | pc :: pc' :: rest, s, h => by
    intro t hst ht2
    simp only [walkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hok⟩, hrest⟩ := h
    obtain ⟨_, _, _, hP, hQ⟩ := pieceOK_facts hok
    rcases lt_or_ge t (pc.h : ℝ) with hth | hth
    · refine ⟨pc, by simp, hok, by rw [hl]; exact hst, hth.le, fun p hp => ?_, fun p hp => ?_⟩
      · have : (p.2 : ℝ) ≤ pc.l := by exact_mod_cast hP p hp
        rw [hl] at this; linarith
      · have : (pc.h : ℝ) ≤ p.2 := by exact_mod_cast hQ p hp
        linarith
    · obtain ⟨q, hq, rest'⟩ := walkFrom_sound f pr (pc' :: rest) pc.h hrest t hth ht2
      exact ⟨q, List.mem_cons_of_mem _ hq, rest'⟩

/-- **The walk gives the slack at every `t ∈ [0, 2]`.** -/
theorem walkOK_sound {f : ℕ} {pr : Prof} {ps : List Piece} (hw : walkOK f pr ps = true)
    (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ pc ∈ ps, (∀ p ∈ pr.P pc, (p.2 : ℝ) ≤ t) ∧ (∀ p ∈ pr.Q pc, t < (p.2 : ℝ)) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ t → x ≤ pr.u → 0 ≤ pieceG pr pc x t := by
  obtain ⟨pc, hpc, hok, hlt, hth, hP, hQ⟩ := walkFrom_sound f pr ps 0 hw t (by simpa using ht0) ht2
  exact ⟨pc, hpc, hP, hQ, fun x hx0 hxt hxu => pieceOK_sound hok t hlt hth x hx0 hxt hxu⟩

end PoissonReserve.Paper1
