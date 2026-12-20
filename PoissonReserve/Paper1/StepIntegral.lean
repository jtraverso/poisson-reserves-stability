module

public import PoissonReserve.Paper1.Bernstein
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exact integrals of piecewise polynomials

`antiP p` is the antiderivative of the polynomial `p` (coefficient list) vanishing at `0`;
`integral_evalP`: `∫ₐᵇ p = P(b) - P(a)`. A *segment list* `[(l₀,h₀,p₀), (l₁,h₁,p₁), …]` with
`h_k = l_{k+1}` describes a piecewise polynomial; `integral_segs`: a function equal to `p_k` on each
open segment is integrable and its integral is the sum of the exact segment integrals `segSum`,
which the kernel evaluates in `ℚ`.
-/

@[expose] public section


noncomputable section
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1

theorem continuous_evalP : ∀ p : List ℚ, Continuous (evalP p)
  | [] => by simp only [evalP]; exact continuous_const
  | a :: r => by
    have := continuous_evalP r
    simp only [evalP]
    exact continuous_const.add (continuous_id.mul this)

/-- Product of polynomials. -/
def mulP : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: r, q => addP (scaleP a q) (0 :: mulP r q)

theorem evalP_mulP : ∀ p q (x : ℝ), evalP (mulP p q) x = evalP p x * evalP q x
  | [], q, x => by simp [mulP, evalP]
  | a :: r, q, x => by
    simp only [mulP, evalP_addP, evalP_scaleP, evalP, evalP_mulP r q x]; ring

def antiAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, a :: r => (a / k) :: antiAux (k + 1) r

/-- The antiderivative vanishing at `0`. -/
def antiP (p : List ℚ) : List ℚ := 0 :: antiAux 1 p

theorem hasDerivAt_antiAux (x : ℝ) : ∀ (p : List ℚ) (k : ℕ), 1 ≤ k →
    HasDerivAt (fun y => evalP (antiAux k p) y * y ^ k) (evalP p x * x ^ (k - 1)) x
  | [], k, _ => by simp only [antiAux, evalP, zero_mul]; exact hasDerivAt_const _ _
  | a :: r, k, hk => by
    have ih := hasDerivAt_antiAux x r (k + 1) (by omega)
    have hk0 : (k : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h1 : HasDerivAt (fun y : ℝ => ((a / k : ℚ) : ℝ) * y ^ k)
        (((a / k : ℚ) : ℝ) * ((k : ℝ) * x ^ (k - 1))) x := by
      have := HasDerivAt.const_mul (((a / k : ℚ) : ℝ)) (hasDerivAt_pow k x)
      simpa using this
    have h2 := h1.add ih
    have e1 : (fun y : ℝ => evalP (antiAux k (a :: r)) y * y ^ k) =
        fun y => ((a / k : ℚ) : ℝ) * y ^ k + evalP (antiAux (k + 1) r) y * y ^ (k + 1) := by
      funext y; simp only [antiAux, evalP]; ring
    rw [e1]
    convert h2 using 1
    simp only [evalP, Nat.add_sub_cancel]
    push_cast
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem hasDerivAt_antiP (p : List ℚ) (x : ℝ) : HasDerivAt (evalP (antiP p)) (evalP p x) x := by
  have := hasDerivAt_antiAux x p 1 le_rfl
  have e : evalP (antiP p) = fun y => evalP (antiAux 1 p) y * y ^ 1 := by
    funext y; simp [antiP, evalP]; ring
  rw [e]; simpa using this

theorem integral_evalP (p : List ℚ) (a b : ℝ) :
    ∫ x in a..b, evalP p x = evalP (antiP p) b - evalP (antiP p) a :=
  integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_antiP p x)
    ((continuous_evalP p).intervalIntegrable a b)

/-- Exact integral of a polynomial over `[l, h]`, in `ℚ`. -/
def integQ (p : List ℚ) (l h : ℚ) : ℚ := evalQ' (antiP p) h - evalQ' (antiP p) l
where evalQ' : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: r, x => a + x * evalQ' r x

theorem evalQ'_cast : ∀ (p : List ℚ) (x : ℚ), ((integQ.evalQ' p x : ℚ) : ℝ) = evalP p x
  | [], x => by simp [integQ.evalQ', evalP]
  | a :: r, x => by simp [integQ.evalQ', evalP, evalQ'_cast r x]

theorem integQ_cast (p : List ℚ) (l h : ℚ) :
    ((integQ p l h : ℚ) : ℝ) = ∫ x in (l : ℝ)..h, evalP p x := by
  rw [integral_evalP, integQ]; push_cast; rw [evalQ'_cast, evalQ'_cast]

/-- A segment `(l, h, p)`. -/
abbrev Seg := ℚ × ℚ × List ℚ

/-- Contiguous segments from `a`, with `l ≤ h`; returns the end point. -/
def segsEnd : ℚ → List Seg → ℚ
  | a, [] => a
  | _, σ :: rest => segsEnd σ.2.1 rest

def segsOK : ℚ → List Seg → Bool
  | _, [] => true
  | a, σ :: rest => decide (σ.1 = a) && decide (σ.1 ≤ σ.2.1) && segsOK σ.2.1 rest

def segSum : List Seg → ℚ
  | [] => 0
  | σ :: rest => integQ σ.2.2 σ.1 σ.2.1 + segSum rest

theorem integral_segs (g : ℝ → ℝ) : ∀ (segs : List Seg) (a : ℚ), segsOK a segs = true →
    (∀ σ ∈ segs, ∀ z ∈ Ioo (σ.1 : ℝ) σ.2.1, g z = evalP σ.2.2 z) →
    IntervalIntegrable g volume (a : ℝ) (segsEnd a segs) ∧
      ∫ z in (a : ℝ)..(segsEnd a segs), g z = segSum segs
  | [], a, _, _ => by simp [segsEnd, segSum]
  | σ :: rest, a, hok, hg => by
    simp only [segsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hl, hlh⟩, hrest⟩ := hok
    obtain ⟨ih1, ih2⟩ := integral_segs g rest σ.2.1 hrest (fun τ hτ => hg τ (by simp [hτ]))
    have hlhR : (σ.1 : ℝ) ≤ σ.2.1 := by exact_mod_cast hlh
    have heq : EqOn g (evalP σ.2.2) (Ioo (σ.1 : ℝ) σ.2.1) := fun z hz => hg σ (by simp) z hz
    have heq' : EqOn g (evalP σ.2.2) (uIoo (σ.1 : ℝ) σ.2.1) := by
      rw [uIoo_of_le hlhR]; exact heq
    have hI1 : IntervalIntegrable g volume (σ.1 : ℝ) σ.2.1 :=
      (intervalIntegrable_congr_uIoo heq').2 ((continuous_evalP σ.2.2).intervalIntegrable _ _)
    have hval : ∫ z in (σ.1 : ℝ)..σ.2.1, g z = integQ σ.2.2 σ.1 σ.2.1 := by
      rw [integral_congr_Ioo_of_le hlhR heq, integQ_cast]
    simp only [segsEnd, segSum]
    rw [← hl]
    refine ⟨hI1.trans ih1, ?_⟩
    rw [← integral_add_adjacent_intervals hI1 ih1, hval, ih2]; push_cast; ring

end PoissonReserve.Paper1
