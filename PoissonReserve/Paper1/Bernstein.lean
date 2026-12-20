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

/-- Bernstein test on `[l, h]`. -/
def bernOK (p : List ℚ) (l h : ℚ) : Bool :=
  (toHom (compP l (h - l) p)).all (fun a => decide (0 ≤ a))

theorem bernOK_sound {p : List ℚ} {l h : ℚ} (hb : bernOK p l h = true) (hlh : l ≤ h) :
    ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ h → 0 ≤ evalP p x := by
  intro x hlx hxh
  have hall : ∀ a ∈ toHom (compP l (h - l) p), 0 ≤ a := by
    intro a ha
    have := List.all_eq_true.1 hb a ha
    simpa using this
  rcases eq_or_lt_of_le hlh with heq | hlt
  · have hx : x = l := by
      have : (h : ℝ) = l := by exact_mod_cast heq.symm
      linarith
    have := evalH_nonneg (t := 0) (s := 1 - 0) le_rfl (by norm_num) _ hall
    rw [evalH_toHom, evalP_compP] at this
    simpa [hx] using this
  · have hw : (0 : ℝ) < (h : ℝ) - l := by
      have : (l : ℝ) < h := by exact_mod_cast hlt
      linarith
    set t : ℝ := (x - l) / ((h : ℝ) - l) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hw.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hw]; linarith
    have := evalH_nonneg (t := t) (s := 1 - t) ht0 (by linarith) _ hall
    rw [evalH_toHom, evalP_compP] at this
    have hx : (l : ℝ) + ((h - l : ℚ) : ℝ) * t = x := by
      rw [ht]; push_cast; field_simp; ring
    rwa [hx] at this

/-- Bisection with fuel. -/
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
