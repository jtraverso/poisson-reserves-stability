module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# P5: exact Bernstein sign checker in one variable

Polynomials are lists of rational coefficients in ascending powers. `bernOK p l h` substitutes
`x = l + (h - l) t`, writes the result in the homogeneous basis `t^j (1-t)^{n-j}` (Horner's rule,
with `(t + s)^m` kept by degree elevation) and checks that every coefficient is nonnegative.
`certRec` bisects up to a fuel bound. `certRec_sound`: acceptance gives `0 ≤ p(x)` on `[l, h]`.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-- Real evaluation of a rational coefficient list (ascending powers). -/
noncomputable def evalP : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: r, x => (a : ℝ) + x * evalP r x

/-- Pointwise sum (the shorter list is padded by zeros). -/
def addP : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

def scaleP (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)

theorem evalP_addP : ∀ p q x, evalP (addP p q) x = evalP p x + evalP q x
  | [], q, x => by simp [addP, evalP]
  | a :: p, [], x => by simp [addP, evalP]
  | a :: p, b :: q, x => by
    simp only [addP, evalP, evalP_addP p q x]; push_cast; ring

theorem evalP_scaleP (c : ℚ) : ∀ p x, evalP (scaleP c p) x = c * evalP p x
  | [], x => by simp [scaleP, evalP]
  | a :: p, x => by
    have := evalP_scaleP c p x
    simp only [scaleP, List.map_cons] at this ⊢
    simp only [evalP, this]; push_cast; ring

/-- Composition with `l + w t`. -/
def compP (l w : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: r => addP [a] (addP (scaleP l (compP l w r)) (0 :: scaleP w (compP l w r)))

theorem evalP_compP (l w : ℚ) : ∀ p (t : ℝ), evalP (compP l w p) t = evalP p (l + w * t)
  | [], t => by simp [compP, evalP]
  | a :: r, t => by
    simp only [compP, evalP_addP, evalP, evalP_scaleP, evalP_compP l w r t]
    push_cast; ring

/-! ## Homogeneous form in `(t, s)` -/

/-- `Σ h_j t^j s^{m-j}` with `m + 1` the length. -/
noncomputable def evalH : List ℚ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | h :: r, t, s => (h : ℝ) * s ^ r.length + t * evalH r t s

theorem evalH_addP : ∀ p q t s, p.length = q.length →
    evalH (addP p q) t s = evalH p t s + evalH q t s
  | [], q, t, s, h => by simp [addP, evalH]
  | a :: p, [], t, s, h => by simp at h
  | a :: p, b :: q, t, s, h => by
    have hl : p.length = q.length := by simpa using h
    have hlen : (addP p q).length = p.length := by
      clear h; induction p generalizing q with
      | nil => cases q <;> simp_all [addP]
      | cons x p ih => cases q with
        | nil => simp at hl
        | cons y q => simp [addP, ih q (by simpa using hl)]
    simp only [addP, evalH, evalH_addP p q t s hl, hlen, hl]; push_cast; ring

theorem addP_length : ∀ p q : List ℚ, p.length = q.length → (addP p q).length = p.length
  | [], q, _ => by simp_all [addP]
  | a :: p, [], h => by simp at h
  | a :: p, b :: q, h => by simp [addP, addP_length p q (by simpa using h)]

theorem evalH_scaleP (c : ℚ) : ∀ p t s, evalH (scaleP c p) t s = c * evalH p t s
  | [], t, s => by simp [scaleP, evalH]
  | a :: p, t, s => by
    have := evalH_scaleP c p t s
    simp only [scaleP, List.map_cons] at this ⊢
    simp only [evalH, this, List.length_map]; push_cast; ring

theorem evalH_snoc : ∀ p t s, evalH (p ++ [0]) t s = s * evalH p t s
  | [], t, s => by simp [evalH]
  | a :: p, t, s => by
    simp only [List.cons_append, evalH, evalH_snoc p t s, List.length_append, List.length_cons,
      List.length_nil]
    ring

/-- Coefficients of `(t + s)^m`. -/
def binomRow : ℕ → List ℚ
  | 0 => [1]
  | m + 1 => addP (0 :: binomRow m) (binomRow m ++ [0])

theorem binomRow_length : ∀ m, (binomRow m).length = m + 1
  | 0 => rfl
  | m + 1 => by
    rw [binomRow, addP_length _ _ (by simp [binomRow_length m])]; simp [binomRow_length m]

theorem evalH_binomRow (t s : ℝ) : ∀ m, evalH (binomRow m) t s = (t + s) ^ m
  | 0 => by simp [binomRow, evalH]
  | m + 1 => by
    rw [binomRow, evalH_addP _ _ _ _ (by simp [binomRow_length m]), evalH_snoc, evalH_binomRow t s m]
    simp only [evalH, Rat.cast_zero, zero_mul, zero_add, evalH_binomRow t s m]; ring

/-- Homogeneous form of `q` at degree `q.length - 1`. -/
def toHom : List ℚ → List ℚ
  | [] => []
  | c :: r => addP (scaleP c (binomRow r.length)) (0 :: toHom r)

theorem toHom_length : ∀ q, (toHom q).length = q.length
  | [] => rfl
  | c :: r => by
    rw [toHom, addP_length _ _ (by simp [scaleP, binomRow_length, toHom_length r])]
    simp [scaleP, binomRow_length]

theorem evalH_toHom (t : ℝ) : ∀ q, evalH (toHom q) t (1 - t) = evalP q t
  | [] => by simp [toHom, evalH, evalP]
  | c :: r => by
    rw [toHom, evalH_addP _ _ _ _ (by simp [scaleP, binomRow_length, toHom_length r]),
      evalH_scaleP, evalH_binomRow]
    simp only [evalH, Rat.cast_zero, zero_mul, zero_add, evalH_toHom t r, evalP]
    simp

theorem evalH_nonneg {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ p : List ℚ, (∀ a ∈ p, 0 ≤ a) → 0 ≤ evalH p t s
  | [], _ => by simp [evalH]
  | a :: p, h => by
    simp only [evalH]
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast h a (by simp)
    have := evalH_nonneg ht hs p (fun b hb => h b (by simp [hb]))
    positivity

/-! ## The checker -/

namespace IntegerBernstein

def addZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addZ p q

def scaleZ (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

def binomZ : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => addZ (0 :: binomZ n) (binomZ n ++ [0])

private def asRat (p : List ℤ) : List ℚ := p.map ((↑) : ℤ → ℚ)

private theorem asRat_add : ∀ p q, asRat (addZ p q) = addP (asRat p) (asRat q)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => by
    have ih := asRat_add p q
    simp only [asRat, addZ, addP, List.map_cons, Int.cast_add] at ih ⊢
    rw [ih]

private theorem asRat_scale (c : ℤ) (p : List ℤ) :
    asRat (scaleZ c p) = scaleP (c : ℚ) (asRat p) := by
  simp [scaleZ, scaleP, asRat, List.map_map, Function.comp_def]

private theorem asRat_binom : ∀ n, asRat (binomZ n) = binomRow n
  | 0 => by simp [asRat, binomZ, binomRow]
  | n+1 => by
    simp only [binomZ, asRat_add, binomRow]
    have ih := asRat_binom n
    simp only [asRat, List.map_cons, List.map_append, List.map_nil, Int.cast_zero] at ih ⊢
    rw [ih]

/-- Return a positive denominator and the corresponding integer homogeneous coefficients. -/
def homZ (l h : ℚ) : List ℚ → ℤ × List ℤ
  | [] => (1, [])
  | a :: p =>
    let (d, q) := homZ l h p
    let e : ℤ := (l.den : ℤ) * h.den
    (d * e * a.den, addZ (scaleZ (d * e * a.num) (binomZ p.length))
      (addZ (scaleZ (l.num * h.den * a.den) q ++ [0]) (0 :: scaleZ (h.num * l.den * a.den) q)))

private theorem homZ_pos (l h : ℚ) : ∀ p, 0 < (homZ l h p).1
  | [] => by simp [homZ]
  | a :: p => by
    have hd := homZ_pos l h p
    have hl := l.den_pos
    have hh := h.den_pos
    have ha := a.den_pos
    simp only [homZ]
    positivity

private theorem homZ_length (l h : ℚ) : ∀ p, (homZ l h p).2.length = p.length
  | [] => rfl
  | a :: p => by
    have hp := homZ_length l h p
    generalize hq : homZ l h p = r at hp ⊢
    obtain ⟨d, q⟩ := r
    rw [homZ, hq]
    change (addZ _ (addZ _ _)).length = _
    have length_asRat (v : List ℤ) : (asRat v).length = v.length := by simp [asRat]
    rw [← length_asRat, asRat_add, asRat_add, asRat_scale, asRat_binom]
    simp only [asRat, List.map_append, List.map_cons, List.map_nil, Int.cast_zero]
    change (addP _ (addP (asRat (scaleZ _ q) ++ [0]) (0 :: asRat (scaleZ _ q)))).length = _
    rw [asRat_scale, asRat_scale]
    have hleft (b : ℚ) : (scaleP b (asRat q) ++ [0]).length = p.length + 1 := by
      simp [scaleP, length_asRat, hp]
    have hright (b : ℚ) : (0 :: scaleP b (asRat q)).length = p.length + 1 := by
      simp [scaleP, length_asRat, hp]
    have houter (b : ℚ) : (scaleP b (binomRow p.length)).length = p.length + 1 := by
      simp [scaleP, binomRow_length]
    rw [addP_length _ _ (by rw [addP_length _ _ ((hleft _).trans (hright _).symm)]; exact (houter _).trans (hleft _).symm)]
    exact houter _

private theorem homZ_eval (l h : ℚ) (t s : ℝ) (hts : t + s = 1) :
    ∀ p, evalH (asRat (homZ l h p).2) t s =
      ((homZ l h p).1 : ℝ) * evalP p ((l : ℝ) * s + (h : ℝ) * t)
  | [] => by simp [homZ, asRat, evalH, evalP]
  | a :: p => by
    have hp := homZ_length l h p
    have he := homZ_eval l h t s hts p
    generalize hq : homZ l h p = r at hp he ⊢
    obtain ⟨d, q⟩ := r
    rw [homZ, hq]
    simp only [asRat_add, asRat_scale, asRat_binom]
    simp only [asRat, List.map_append, List.map_cons, List.map_nil, Int.cast_zero]
    change evalH (addP _ (addP (asRat (scaleZ _ q) ++ [0])
      (0 :: asRat (scaleZ _ q)))) t s = _
    rw [asRat_scale, asRat_scale]
    have hlen : (asRat q).length = p.length := by simpa [asRat] using hp
    have hleft (b : ℚ) : (scaleP b (asRat q) ++ [0]).length = p.length + 1 := by simp [scaleP, hlen]
    have hright (b : ℚ) : (0 :: scaleP b (asRat q)).length = p.length + 1 := by simp [scaleP, hlen]
    rw [evalH_addP _ _ _ _ (by rw [addP_length _ _ ((hleft _).trans (hright _).symm)]; simp [scaleP, binomRow_length, hlen])]
    rw [evalH_addP _ _ _ _ ((hleft _).trans (hright _).symm)]
    simp only [evalH_scaleP, evalH_snoc, evalH_binomRow, hts, one_pow, mul_one, evalH,
      Rat.cast_zero, zero_mul, zero_add, he, evalP]
    push_cast
    rw [Rat.cast_def a, Rat.cast_def l, Rat.cast_def h]
    have hl : (l.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.den_ne_zero
    have hh : (h.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.den_ne_zero
    have ha : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
    field_simp

end IntegerBernstein

open IntegerBernstein

def bernOK (p : List ℚ) (l h : ℚ) : Bool :=
  (homZ l h p).2.all (fun a => decide (0 ≤ a))

theorem bernOK_sound {p : List ℚ} {l h : ℚ} (hb : bernOK p l h = true)
    (hlh : l ≤ h) : ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ h → 0 ≤ evalP p x := by
  have hall : ∀ a ∈ asRat (homZ l h p).2, 0 ≤ a := by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ha
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hb b hb')
  have hd : 0 < ((homZ l h p).1 : ℝ) := by exact_mod_cast homZ_pos l h p
  have ht (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
      0 ≤ evalP p ((l : ℝ) * (1 - t) + (h : ℝ) * t) := by
    have hh := evalH_nonneg h0 (sub_nonneg.mpr h1) _ hall
    rw [homZ_eval l h t (1-t) (by ring)] at hh
    exact nonneg_of_mul_nonneg_right hh hd
  intro x hlx hxh
  rcases eq_or_lt_of_le hlh with rfl | hlt
  · have hx : x = (l : ℝ) := le_antisymm hxh hlx
    simpa [hx] using ht 0 le_rfl zero_le_one
  · have hw : 0 < (h : ℝ) - (l : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
    let t : ℝ := (x - (l : ℝ)) / ((h : ℝ) - (l : ℝ))
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlx) hw.le
    have ht1 : t ≤ 1 := (div_le_one hw).mpr (sub_le_sub_right hxh _)
    have hx : (l : ℝ) * (1 - t) + (h : ℝ) * t = x := by
      dsimp [t]
      field_simp
      ring
    rw [← hx]
    exact ht t ht0 ht1

def certRec : ℕ → List ℚ → ℚ → ℚ → Bool
  | 0, p, l, h => bernOK p l h
  | f + 1, p, l, h => bernOK p l h || (certRec f p l ((l + h) / 2) && certRec f p ((l + h) / 2) h)

theorem certRec_sound : ∀ (f : ℕ) {p : List ℚ} {l h : ℚ}, certRec f p l h = true → l ≤ h →
    ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ h → 0 ≤ evalP p x
  | 0, p, l, h, hc, hlh => bernOK_sound hc hlh
  | f + 1, p, l, h, hc, hlh => by
    intro x hlx hxh
    simp only [certRec, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨h1, h2⟩
    · exact bernOK_sound hc hlh x hlx hxh
    · have hm1 : l ≤ (l + h) / 2 := by linarith
      have hm2 : (l + h) / 2 ≤ h := by linarith
      by_cases hx : x ≤ (((l + h) / 2 : ℚ) : ℝ)
      · exact certRec_sound f h1 hm1 x hlx hx
      · exact certRec_sound f h2 hm2 x (by linarith) hxh

/-- Sanity check: `x² - x + 1/4 + 1/10^6 ≥ 0` on `[0, 1]`. -/
example : certRec 12 [1/4 + 1/1000000, -1, 1] 0 1 = true := by decide +kernel

end PoissonReserve.Paper1
