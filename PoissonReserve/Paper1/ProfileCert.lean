module

public import PoissonReserve.Paper1.ReaderPieces
public import PoissonReserve.Paper1.TangentCells
public import PoissonReserve.Paper1.ReaderBank

/-!
# P5: a profile certificate and its soundness

A certificate carries the target `g`, the size threshold `S₀`, the profile `φ = (A, B, hinges)`,
the mesh cells of the capacity reciprocal (each with a tangent reference `r` and a capacity line
`α + β z`), the error `err`, the bank constants and the slack pieces. `certOK` is a boolean the
kernel evaluates. `cert_sound` turns it into the reserve inequality of `reserve_of_slack`
for every size `s ≥ S₀`, every degree and every capacity sequence below the cells' lines.
-/

@[expose] public section


open scoped BigOperators
namespace PoissonReserve.Paper1

/-- Rational evaluation of the profile. -/
def phiQ (A B : ℚ) (hs : List (ℚ × ℚ)) (t : ℚ) : ℚ :=
  A + B * t + (hs.map fun p => p.1 * max 0 (t - p.2)).sum

theorem hinge_cast (hs : List (ℚ × ℚ)) (t : ℚ) :
    (((hs.map fun p => p.1 * max 0 (t - p.2)).sum : ℚ) : ℝ) = hingeVal (realH hs) (t : ℝ) := by
  induction hs with
  | nil => simp [hingeVal, realH]
  | cons p hs ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, hingeVal, realH] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem phiQ_cast (A B : ℚ) (hs : List (ℚ × ℚ)) (t : ℚ) :
    ((phiQ A B hs t : ℚ) : ℝ) = phiH A B (realH hs) t := by
  unfold phiQ phiH
  rw [← hinge_cast]
  simp only [Rat.cast_add, Rat.cast_mul]

/-- On an interval with no hinge inside, the profile is affine. -/
theorem phiH_affine (A B : ℚ) (hs : List (ℚ × ℚ)) (l h : ℝ)
    (hno : ∀ p ∈ hs, (p.2 : ℝ) ≤ l ∨ h ≤ (p.2 : ℝ)) :
    ∃ a b : ℝ, ∀ z, l ≤ z → z ≤ h → phiH A B (realH hs) z = a + b * z := by
  induction hs with
  | nil => exact ⟨A, B, fun z _ _ => by simp [phiH, hingeVal, realH]⟩
  | cons p hs ih =>
    obtain ⟨a, b, hab⟩ := ih fun q hq => hno q (by simp [hq])
    have hp := hno p (by simp)
    have key : ∀ z, l ≤ z → z ≤ h → phiH A B (realH (p :: hs)) z =
        phiH A B (realH hs) z + (p.1 : ℝ) * max 0 (z - p.2) := by
      intro z _ _
      simp only [phiH, hingeVal, realH, List.map_cons, List.sum_cons]; ring
    rcases hp with hp | hp
    · refine ⟨a - p.1 * p.2, b + p.1, fun z hz0 hz1 => ?_⟩
      rw [key z hz0 hz1, hab z hz0 hz1, max_eq_right (by linarith)]; ring
    · refine ⟨a, b, fun z hz0 hz1 => ?_⟩
      rw [key z hz0 hz1, hab z hz0 hz1, max_eq_left (by linarith)]; ring

theorem phiH_interp (A B : ℚ) (hs : List (ℚ × ℚ)) (l h : ℝ) (hlh : l < h)
    (hno : ∀ p ∈ hs, (p.2 : ℝ) ≤ l ∨ h ≤ (p.2 : ℝ)) (z : ℝ) (hz0 : l ≤ z) (hz1 : z ≤ h) :
    phiH A B (realH hs) z = phiH A B (realH hs) l +
      (phiH A B (realH hs) h - phiH A B (realH hs) l) / (h - l) * (z - l) := by
  obtain ⟨a, b, hab⟩ := phiH_affine A B hs l h hno
  rw [hab z hz0 hz1, hab l le_rfl hlh.le, hab h hlh.le le_rfl]
  have : h - l ≠ 0 := by linarith
  field_simp; ring

/-! ## Cells -/

structure Cell where
  (l h r α β : ℚ)

instance : Inhabited Cell := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- One cell: tangent check, no hinge inside, capacity above `1/S₀`, error bound. -/
def cellGood (g S0 A B err : ℚ) (hs : List (ℚ × ℚ)) (c : Cell) : Bool :=
  cellOK g c.r c.α c.β c.l c.h (phiQ A B hs c.l) (phiQ A B hs c.h) &&
  hs.all (fun p => decide (p.2 ≤ c.l ∨ c.h ≤ p.2)) &&
  decide (1 / S0 < c.α + c.β * c.l) &&
  (decide (1 / S0 < c.α + c.β * c.h) ||
    decide (c.h = 2) && decide (0 ≤ c.α + 2 * c.β) && decide (c.β < -1 / 2)) &&
  decide (-(phiQ A B hs c.l) * (g / (1 - 3 * g)) ≤ err) &&
  decide (-(phiQ A B hs c.h) * (g / (1 - 3 * g)) ≤ err)

/-- The cells tile `[s, 2]`. -/
def cellsFrom (ok : Cell → Bool) : ℚ → List Cell → Bool
  | _, [] => false
  | s, [c] => decide (c.l = s) && decide (c.h = 2) && ok c
  | s, c :: rest => decide (c.l = s) && ok c && cellsFrom ok c.h rest

theorem cellsFrom_cover (ok : Cell → Bool) (hlt : ∀ c, ok c = true → c.l < c.h) :
    ∀ (cs : List Cell) (s : ℚ), cellsFrom ok s cs = true → ∀ z : ℝ, (s : ℝ) ≤ z → z ≤ 2 →
      ∃ c ∈ cs, ok c = true ∧ (c.l : ℝ) ≤ z ∧ z ≤ c.h
  | [], s, h => by simp [cellsFrom] at h
  | [c], s, h => by
    intro z hs hz
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hh⟩, hok⟩ := h
    exact ⟨c, by simp, hok, by rw [hl]; exact hs, by rw [hh]; exact_mod_cast hz⟩
  | c :: c' :: rest, s, h => by
    intro z hs hz
    simp only [cellsFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hok⟩, hrest⟩ := h
    rcases le_or_gt z (c.h : ℝ) with hzh | hzh
    · exact ⟨c, by simp, hok, by rw [hl]; exact hs, hzh⟩
    · obtain ⟨d, hd, rest'⟩ := cellsFrom_cover ok hlt (c' :: rest) c.h hrest z hzh.le hz
      exact ⟨d, List.mem_cons_of_mem _ hd, rest'⟩

theorem cellGood_lt {g S0 A B err : ℚ} {hs : List (ℚ × ℚ)} {c : Cell}
    (hc : cellGood g S0 A B err hs c = true) : c.l < c.h := by
  simp only [cellGood, cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.1.1.1.1.1.1.1.1.1.2

/-- What a good cell gives at a point. -/
theorem cellGood_sound {g S0 A B err : ℚ} {hs : List (ℚ × ℚ)} {c : Cell}
    (hc : cellGood g S0 A B err hs c = true) (z : ℝ) (hz0 : (c.l : ℝ) ≤ z) (hz1 : z ≤ c.h) :
    phiH A B (realH hs) z ≤ 1 / ((c.α : ℝ) + c.β * z) - g / (1 - g * z) ∧
    (∀ s : ℝ, (S0 : ℝ) ≤ s → 1 ≤ (S0 : ℝ) → z ≤ 2 - 2 / s → 1 < s * (c.α + c.β * z)) ∧
    -phiH A B (realH hs) z * (g / (1 - 3 * g)) ≤ err := by
  have hlt := cellGood_lt hc
  simp only [cellGood, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hcell, hno⟩, hKl⟩, hKh⟩, hel⟩, heh⟩ := hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hKh
  have hlt' : (c.l : ℝ) < c.h := by exact_mod_cast hlt
  have hno' : ∀ p ∈ hs, (p.2 : ℝ) ≤ c.l ∨ (c.h : ℝ) ≤ p.2 := by
    intro p hp
    rcases hno p hp with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hint := phiH_interp A B hs c.l c.h hlt' hno' z hz0 hz1
  have hφl := phiQ_cast A B hs c.l
  have hφh := phiQ_cast A B hs c.h
  set θ := (z - c.l) / ((c.h : ℝ) - c.l) with hθ
  have hhl : (0 : ℝ) < c.h - c.l := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hhl.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hhl]; linarith
  have hz : z = (1 - θ) * c.l + θ * c.h := by rw [hθ]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have := cellOK_sound hcell z hz0 hz1
    rw [hint, ← hφl, ← hφh]; exact this
  · intro s hs hS1 hz2
    have hs0 : 0 < s := by linarith
    have hKl' : 1 / (S0 : ℝ) < c.α + c.β * c.l := by exact_mod_cast hKl
    have hsS : 1 ≤ s * (1 / (S0 : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
    have e : (c.α : ℝ) + c.β * z = (1 - θ) * (c.α + c.β * c.l) + θ * (c.α + c.β * c.h) := by
      rw [hz]; ring
    rcases hKh with hKh | ⟨⟨hh2, hα2⟩, hβ⟩
    · have hKh' : 1 / (S0 : ℝ) < c.α + c.β * c.h := by exact_mod_cast hKh
      have hpt : 1 / (S0 : ℝ) < c.α + c.β * z := by
        rw [e]
        by_cases hθ1' : θ = 1
        · rw [hθ1']; linarith
        · have h1' : 0 < 1 - θ := by
            rcases lt_or_eq_of_le hθ1 with h | h
            · linarith
            · exact absurd h hθ1'
          nlinarith [mul_pos h1' (sub_pos.2 hKl'), mul_nonneg hθ0 (sub_pos.2 hKh').le]
      have := mul_lt_mul_of_pos_left hpt hs0
      linarith
    · have hh2' : (c.h : ℝ) = 2 := by exact_mod_cast hh2
      have hα2' : (0 : ℝ) ≤ c.α + 2 * c.β := by exact_mod_cast hα2
      have hβ' : (c.β : ℝ) < -1 / 2 := by exact_mod_cast hβ
      have e2 : s * ((c.α : ℝ) + c.β * z) = s * (c.α + 2 * c.β) + (-c.β) * (s * (2 - z)) := by ring
      have hsz : 2 ≤ s * (2 - z) := by
        have : 2 / s ≤ 2 - z := by linarith
        rw [div_le_iff₀ hs0] at this; linarith
      have hp1 : 0 ≤ s * ((c.α : ℝ) + 2 * c.β) := mul_nonneg hs0.le hα2'
      nlinarith
  · have hel' : -((phiQ A B hs c.l : ℚ) : ℝ) * ((g : ℝ) / (1 - 3 * g)) ≤ err := by
      exact_mod_cast hel
    have heh' : -((phiQ A B hs c.h : ℚ) : ℝ) * ((g : ℝ) / (1 - 3 * g)) ≤ err := by
      exact_mod_cast heh
    rw [hφl] at hel'; rw [hφh] at heh'
    have e : phiH A B (realH hs) z = (1 - θ) * phiH A B (realH hs) c.l +
        θ * phiH A B (realH hs) c.h := by
      rw [hint, hθ]; field_simp; ring
    rw [e]
    have h1 : 0 ≤ 1 - θ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hel' h1, mul_le_mul_of_nonneg_left heh' hθ0]

/-! ## The certificate -/

structure Cert where
  (g S0 A B err C u0 u1 : ℚ)
  (hs : List (ℚ × ℚ))
  (cells : List Cell)
  (pieces : List Piece)
  (fuel : ℕ)

def Cert.prof (c : Cert) : Prof := ⟨c.A, c.B, c.hs, c.err, c.C, c.u0, c.u1, 1 / c.S0⟩

def certOK (c : Cert) : Bool :=
  decide (0 < c.g) && decide (3 * c.g < 1) && decide (1 ≤ c.S0) && decide (0 ≤ c.err) &&
  c.hs.all (fun p => decide (0 ≤ p.2)) &&
  decide (0 ≤ c.u0) && decide (0 ≤ c.u1) && decide ((c.u0 + 2 * c.u1) / c.S0 ^ 2 < 1) &&
  decide (1 / (1 - (c.u0 + 2 * c.u1) / c.S0 ^ 2) ≤ c.C) &&
  cellsFrom (cellGood c.g c.S0 c.A c.B c.err c.hs) 0 c.cells &&
  walkOK c.fuel c.prof c.pieces

theorem prof_take_drop (c : Cert) (pc : Piece) : c.prof.P pc ++ c.prof.Q pc = c.hs := by
  simp [Prof.P, Prof.Q, Cert.prof]

/-- **Soundness of a profile certificate.** -/
theorem cert_sound (c : Cert) (hc : certOK c = true) (s : ℝ) (hs : (c.S0 : ℝ) ≤ s) (n : ℕ)
    (hn1 : 1 ≤ n) (hn : (n : ℝ) + 1 ≤ 2 * s) (K : ℕ → ℝ)
    (hK : ∀ a < n, 1 ≤ K a ∧ ∃ cl ∈ c.cells, (cl.l : ℝ) ≤ a / s ∧ (a : ℝ) / s ≤ cl.h ∧
      K a ≤ s * (cl.α + cl.β * (a / s)))
    (α : ℝ)
    (hbonus : ∀ pc ∈ c.pieces, (pc.l : ℝ) ≤ n / s → (n : ℝ) / s ≤ pc.h →
      ((pc.A0 : ℝ) * (n / s) - pc.A1) + (1 / s) * (pc.B1 - pc.B0 * (n / s)) ≤ α * (1 / s))
    (Abank : ℝ) (hA0 : 0 ≤ Abank) (hA : Abank ≤ (1 / s) ^ 2 * (c.u0 + c.u1 * ((n : ℝ) / s))) :
    ((1 - Abank) ^ (n + 1))⁻¹ * (uniformProduct K (n + 1) 0 * Real.exp (-α)) ≤
      degreeProfile (c.g / s) (n + 1) := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hc
  obtain ⟨hg, hg3, hS0, herr, hlo, hu0, hu1, hden, hCC, hcells, hwalk⟩ := hc
  have hS0' : (1 : ℝ) ≤ c.S0 := by exact_mod_cast hS0
  have hs0 : 0 < s := by linarith
  have hg' : (0 : ℝ) < c.g := by exact_mod_cast hg
  have hg3' : 3 * (c.g : ℝ) < 1 := by exact_mod_cast hg3
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set t : ℝ := (n : ℝ) / s with htdef
  set x : ℝ := 1 / s with hxdef
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 2 := by rw [htdef, div_le_iff₀ hs0]; linarith
  have hxt : x ≤ t := by rw [hxdef, htdef]; exact div_le_div_of_nonneg_right hnR hs0.le
  have hxu : x ≤ ((1 / c.S0 : ℚ) : ℝ) := by
    push_cast; rw [hxdef]; exact one_div_le_one_div_of_le (by linarith) hs
  -- the cell of every depth
  have hcov := cellsFrom_cover _ (fun cl h => cellGood_lt h) c.cells 0 hcells
  have hK2 : ∀ a, a < n → ∃ cl, cl ∈ c.cells ∧ ((cl.l : ℝ) ≤ a / s ∧ (a : ℝ) / s ≤ cl.h ∧
      K a ≤ s * (cl.α + cl.β * (a / s))) := fun a ha => (hK a ha).2
  choose! cl hclm hclr using hK2
  have hcl0 : ∀ a < n, ((cl a).l : ℝ) ≤ a / s := fun a ha => (hclr a ha).1
  have hcl1 : ∀ a < n, (a : ℝ) / s ≤ (cl a).h := fun a ha => (hclr a ha).2.1
  have hKcl : ∀ a < n, K a ≤ s * ((cl a).α + (cl a).β * (a / s)) := fun a ha => (hclr a ha).2.2
  have hzrange : ∀ a < n, (0 : ℝ) ≤ (a : ℝ) / s ∧ (a : ℝ) / s ≤ 2 := by
    intro a ha
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hs0]
    have : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
    linarith
  have hcellfacts : ∀ a < n, cellGood c.g c.S0 c.A c.B c.err c.hs (cl a) = true := by
    intro a ha
    -- every listed cell is good
    have hall : ∀ d ∈ c.cells, cellGood c.g c.S0 c.A c.B c.err c.hs d = true := by
      clear hcov
      revert hcells
      generalize (0 : ℚ) = s0
      induction c.cells generalizing s0 with
      | nil => intro h; simp [cellsFrom] at h
      | cons d rest ih =>
        intro h
        cases rest with
        | nil =>
          simp only [cellsFrom, Bool.and_eq_true] at h
          intro e he; simp at he; rw [he]; exact h.2
        | cons d' rest' =>
          simp only [cellsFrom, Bool.and_eq_true] at h
          intro e he
          rcases List.mem_cons.1 he with he | he
          · rw [he]; exact h.1.2
          · exact ih d.h h.2 e he
    exact hall _ (hclm a ha)
  set kv : ℕ → ℝ := fun a => ((cl a).α : ℝ) + (cl a).β * ((a : ℝ) / s) with hkv
  have hfacts := fun a (ha : a < n) =>
    cellGood_sound (hcellfacts a ha) ((a : ℝ) / s) (hcl0 a ha) (hcl1 a ha)
  -- the slack at `t`
  obtain ⟨pc, hpc, hok, hlt, hth, hP, hQ⟩ :=
    walkFrom_sound c.fuel c.prof c.pieces 0 hwalk t (by simpa using ht0) ht2
  have hGx := pieceOK_sound hok t hlt hth x (by positivity) hxt hxu
  have hb := hbonus pc hpc hlt hth
  have hF := hF_of_slack (A := c.A) (B := c.B) (P := c.prof.P pc) (Q := c.prof.Q pc)
    (err := c.err) (A0 := pc.A0) (A1 := pc.A1) (B0 := pc.B0) (B1 := pc.B1) (C := c.C)
    (u0 := c.u0) (u1 := c.u1) (α := α) (x := x) (t := t) hP hQ (by linarith) hGx
  rw [prof_take_drop] at hF
  obtain ⟨hA1, hAC⟩ := bankLoss_C c.S0 s Abank c.u0 c.u1 t (by linarith) hs
    (by exact_mod_cast hu0) (by exact_mod_cast hu1) ht0 ht2 hA0 hA
    (by have := hden; exact_mod_cast this)
  have hCC' : 1 / (1 - ((c.u0 : ℝ) + 2 * c.u1) / (c.S0 : ℝ) ^ 2) ≤ c.C := by
    exact_mod_cast hCC
  refine reserve_of_slack K kv c.A c.B (realH c.hs) ?_ n s c.g c.err α Abank c.C c.u0 c.u1
    hs0 hg' hg3' hn (fun a ha => (hK a ha).1) ?_ (fun a ha => hKcl a ha)
    (fun a ha => (hfacts a ha).1) (by exact_mod_cast herr) (fun a ha => (hfacts a ha).2.2)
    hA0 hA1 (hAC.trans hCC') hA hF
  · intro p hp
    simp only [realH, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    show (0 : ℝ) ≤ (q.2 : ℝ)
    exact_mod_cast hlo q hq
  · intro a ha
    have hz2 : (a : ℝ) / s ≤ 2 - 2 / s := by
      have : (a : ℝ) + 2 ≤ 2 * s := by
        have : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
        linarith
      rw [div_le_iff₀ hs0, sub_mul, div_mul_cancel₀ _ hs0.ne']; linarith
    have h1 := (hfacts a ha).2.1 s hs hS0' hz2
    have : 0 < s * kv a := by simp only [hkv]; linarith
    exact pos_of_mul_pos_right this hs0.le

end PoissonReserve.Paper1
