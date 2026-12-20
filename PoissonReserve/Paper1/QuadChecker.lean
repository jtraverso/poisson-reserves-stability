module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# P3: exact checker for piecewise quadratic local inequalities

A local shape is a quadratic form in at most four nonnegative variables, each carrying a
potential, minus the potential of one incoming port. The variables are eliminated exactly once
per shape; what remains for each potential are comparisons of natural numbers.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-! ## Elimination in quadratic forms stored by upper triangles -/

noncomputable def dotR : List ℚ → List ℝ → ℝ
  | a :: r, y :: v => a * y + dotR r v
  | _, _ => 0

noncomputable def evalQ : List (ℚ × List ℚ) → List ℝ → ℝ
  | (a, r) :: Q, y :: v => a * y ^ 2 + 2 * y * dotR r v + evalQ Q v
  | _, _ => 0

def axpy (c : ℚ) : List ℚ → List ℚ → List ℚ
  | a :: r, b :: s => (b + c * a) :: axpy c r s
  | _, s => s

def rankOne (c : ℚ) : List ℚ → List (ℚ × List ℚ) → List (ℚ × List ℚ)
  | x :: r, (a, s) :: Q => (a + c * x * x, axpy (c * x) r s) :: rankOne c r Q
  | _, Q => Q

def wfQ : List (ℚ × List ℚ) → Bool
  | [] => true
  | (_, r) :: Q => r.length == Q.length && wfQ Q

theorem axpy_length (c : ℚ) : ∀ r s, r.length = s.length → (axpy c r s).length = s.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: r, b :: s, h => by
    simp only [axpy, List.length_cons, axpy_length c r s (by simpa using h)]

theorem axpy_dot (c : ℚ) : ∀ r s v, r.length = s.length →
    dotR (axpy c r s) v = dotR s v + c * dotR r v
  | [], s, v, h => by
    have : s = [] := by simpa using h.symm
    subst this; simp [axpy, dotR]
  | _ :: _, [], _, h => by simp at h
  | a :: r, b :: s, [], h => by simp [dotR]
  | a :: r, b :: s, y :: v, h => by
    simp only [axpy, dotR, axpy_dot c r s v (by simpa using h)]
    push_cast; ring

theorem rankOne_spec (c : ℚ) : ∀ r Q v, r.length = Q.length → wfQ Q = true →
    v.length = Q.length →
    evalQ (rankOne c r Q) v = evalQ Q v + c * dotR r v ^ 2
  | [], Q, v, h, _, _ => by
    have : Q = [] := by simpa using h.symm
    subst this; simp [rankOne, dotR]
  | _ :: _, [], _, h, _, _ => by simp at h
  | x :: r, (a, s) :: Q, [], _, _, h => by simp at h
  | x :: r, (a, s) :: Q, y :: v, h, hw, hv => by
    simp only [wfQ, Bool.and_eq_true, beq_iff_eq] at hw
    have hr : r.length = Q.length := by simpa using h
    simp only [rankOne, evalQ, dotR, rankOne_spec c r Q v hr hw.2 (by simpa using hv),
      axpy_dot _ r s v (hr.trans hw.1.symm)]
    push_cast; ring

theorem rankOne_wf (c : ℚ) : ∀ r Q, r.length = Q.length → wfQ Q = true →
    wfQ (rankOne c r Q) = true ∧ (rankOne c r Q).length = Q.length
  | [], Q, _, hw => ⟨hw, rfl⟩
  | _ :: _, [], h, _ => by simp at h
  | x :: r, (a, s) :: Q, h, hw => by
    simp only [wfQ, Bool.and_eq_true, beq_iff_eq] at hw
    have hr : r.length = Q.length := by simpa using h
    obtain ⟨h1, h2⟩ := rankOne_wf c r Q hr hw.2
    simp only [rankOne, wfQ, Bool.and_eq_true, beq_iff_eq, List.length_cons, h2, h1, and_true]
    rw [axpy_length _ _ _ (hr.trans hw.1.symm), hw.1]

/-- Eliminate the first `n` variables; fails unless every pivot is negative. -/
def elimQ : ℕ → List (ℚ × List ℚ) → Option (List (ℚ × List ℚ))
  | 0, Q => some Q
  | n + 1, (a, r) :: Q => if a < 0 then elimQ n (rankOne (-1 / a) r Q) else none
  | _ + 1, [] => none

theorem elimQ_spec : ∀ n Q G, elimQ n Q = some G → wfQ Q = true → ∀ y v : List ℝ,
    y.length = n → (y ++ v).length = Q.length → evalQ Q (y ++ v) ≤ evalQ G v
  | 0, Q, G, h, _, y, v, hy, _ => by
    have : y = [] := by simpa using hy
    subst this; simp only [elimQ, Option.some.injEq] at h; subst h; simp
  | n + 1, [], G, h, _, _, _, _, _ => by simp [elimQ] at h
  | n + 1, (a, r) :: Q, G, h, hw, [], v, hy, _ => by simp at hy
  | n + 1, (a, r) :: Q, G, h, hw, y :: ys, v, hy, hl => by
    simp only [elimQ] at h
    split_ifs at h with ha
    simp only [wfQ, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨w1, w2⟩ := rankOne_wf (-1 / a) r Q hw.1 hw.2
    have hl' : (ys ++ v).length = Q.length := by simpa using hl
    have ih := elimQ_spec n _ G h w1 ys v (by simpa using hy) (by rw [w2]; exact hl')
    rw [rankOne_spec _ r Q _ hw.1 hw.2 hl'] at ih
    refine le_trans ?_ ih
    simp only [List.cons_append, evalQ]
    have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
    set d := dotR r (ys ++ v)
    have key : (a : ℝ) * y ^ 2 + 2 * y * d ≤ ((-1 / a : ℚ) : ℝ) * d ^ 2 := by
      push_cast
      rw [div_mul_eq_mul_div, le_div_iff_of_neg ha']
      nlinarith [sq_nonneg ((a : ℝ) * y + d)]
    linarith

/-! ## Shapes -/

/-- Quadratic form in four variables with couplings `c` to an incoming variable. -/
structure Form4 where
  (m1 m2 m3 m4 r12 r13 r14 r23 r24 r34 c1 c2 c3 c4 : ℚ)
deriving DecidableEq

/-- Quadratic part, the linear load excluded. -/
noncomputable def Form4.quad (F : Form4) (y1 y2 y3 y4 z : ℝ) : ℝ :=
  -(F.m1 * y1 ^ 2 + F.m2 * y2 ^ 2 + F.m3 * y3 ^ 2 + F.m4 * y4 ^ 2) +
    2 * (F.r12 * y1 * y2 + F.r13 * y1 * y3 + F.r14 * y1 * y4 + F.r23 * y2 * y3 +
      F.r24 * y2 * y4 + F.r34 * y3 * y4) +
    2 * z * (F.c1 * y1 + F.c2 * y2 + F.c3 * y3 + F.c4 * y4)

/-- Eliminated form, with natural numerators over `den`. -/
structure GForm where
  (den g11 g12 g13 g14 b1 g22 g23 g24 b2 g33 g34 b3 g44 b4 A : ℕ)

def tailCoeff (t : Bool) : ℚ := if t then 4/25 else 0

/-- The form in the variables `y, ℓ, z` whose elimination gives the local maximum. -/
def Form4.aug (F : Form4) (t1 t2 t3 t4 : Bool) : List (ℚ × List ℚ) :=
  [(-F.m1 + tailCoeff t1, [F.r12, F.r13, F.r14, 1, 0, 0, 0, F.c1]),
   (-F.m2 + tailCoeff t2, [F.r23, F.r24, 0, 1, 0, 0, F.c2]),
   (-F.m3 + tailCoeff t3, [F.r34, 0, 0, 1, 0, F.c3]),
   (-F.m4 + tailCoeff t4, [0, 0, 0, 1, F.c4]),
   (0, [0, 0, 0, 0]), (0, [0, 0, 0]), (0, [0, 0]), (0, [0]), (0, [])]

def GForm.toQ (G : GForm) : List (ℚ × List ℚ) :=
  [(G.g11 / G.den, [G.g12 / G.den, G.g13 / G.den, G.g14 / G.den, G.b1 / G.den]),
   (G.g22 / G.den, [G.g23 / G.den, G.g24 / G.den, G.b2 / G.den]),
   (G.g33 / G.den, [G.g34 / G.den, G.b3 / G.den]),
   (G.g44 / G.den, [G.b4 / G.den]), (G.A / G.den, [])]

def GForm.ok (G : GForm) (F : Form4) (t1 t2 t3 t4 : Bool) : Bool :=
  decide (0 < G.den) && decide (elimQ 4 (F.aug t1 t2 t3 t4) = some G.toQ)

def GForm.cst (G : GForm) (l1 l2 l3 l4 : ℕ) : ℕ :=
  l1 * (G.g11 * l1 + 2 * (G.g12 * l2 + G.g13 * l3 + G.g14 * l4)) +
    l2 * (G.g22 * l2 + 2 * (G.g23 * l3 + G.g24 * l4)) +
    l3 * (G.g33 * l3 + 2 * (G.g34 * l4)) + l4 * (G.g44 * l4)

def GForm.lin (G : GForm) (l1 l2 l3 l4 : ℕ) : ℕ :=
  2 * (G.b1 * l1 + G.b2 * l2 + G.b3 * l3 + G.b4 * l4)

theorem GForm.bound (G : GForm) (F : Form4) (t1 t2 t3 t4 : Bool) (h : G.ok F t1 t2 t3 t4 = true)
    (l1 l2 l3 l4 : ℕ) (y1 y2 y3 y4 z : ℝ) :
    G.den * (F.quad y1 y2 y3 y4 z + (tailCoeff t1 * y1 ^ 2 + tailCoeff t2 * y2 ^ 2 +
      tailCoeff t3 * y3 ^ 2 + tailCoeff t4 * y4 ^ 2) +
      2 * (l1 * y1 + l2 * y2 + l3 * y3 + l4 * y4)) ≤
      G.A * z ^ 2 + G.lin l1 l2 l3 l4 * z + G.cst l1 l2 l3 l4 := by
  simp only [GForm.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : (0 : ℝ) < G.den := by exact_mod_cast h.1
  have h1 := elimQ_spec 4 _ _ h.2 (by simp [Form4.aug, wfQ]) [y1, y2, y3, y4]
    [(l1 : ℝ), l2, l3, l4, z] rfl (by simp [Form4.aug])
  simp only [Form4.aug, GForm.toQ, evalQ, dotR, List.cons_append, List.nil_append] at h1
  push_cast at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hd.le
  have e : (G.den : ℝ) * (G.g11 / G.den * (l1:ℝ) ^ 2 + 2 * l1 * (G.g12 / G.den * l2 +
      (G.g13 / G.den * l3 + (G.g14 / G.den * l4 + (G.b1 / G.den * z + 0)))) +
      (G.g22 / G.den * (l2:ℝ) ^ 2 + 2 * l2 * (G.g23 / G.den * l3 + (G.g24 / G.den * l4 +
        (G.b2 / G.den * z + 0))) +
      (G.g33 / G.den * (l3:ℝ) ^ 2 + 2 * l3 * (G.g34 / G.den * l4 + (G.b3 / G.den * z + 0)) +
      (G.g44 / G.den * (l4:ℝ) ^ 2 + 2 * l4 * (G.b4 / G.den * z + 0) +
      (G.A / G.den * z ^ 2 + 2 * z * 0 + 0))))) =
      G.A * z ^ 2 + G.lin l1 l2 l3 l4 * z + G.cst l1 l2 l3 l4 := by
    simp only [GForm.lin, GForm.cst]
    push_cast
    field_simp
    ring
  rw [e] at h2
  refine le_trans (le_of_eq ?_) h2
  simp only [Form4.quad]
  ring

/-! ## Piecewise potentials -/

/-- Branch `(4/25 if t) y² + 2 (l - D) y + cp - cn`. -/
structure Branch where
  (t : Bool) (l cp cn : ℕ)

/-- Knots with values, final slope and branches, in natural units. -/
structure PotN where
  (knots : List (ℕ × ℕ)) (s : ℕ) (brs : List Branch)

/-- Piecewise affine function with a quadratic tail. -/
noncomputable def potR (s : ℕ) : List (ℕ × ℕ) → ℝ → ℝ
  | (a, u) :: (b, v) :: R, z =>
    if z ≤ b then u + ((v : ℝ) - u) / ((b : ℝ) - a) * (z - a) else potR s ((b, v) :: R) z
  | [(a, u)], z => u + s * (z - a) + 4/25 * (z - a) ^ 2
  | [], _ => 0

noncomputable def Branch.val (b : Branch) (D : ℕ) (y : ℝ) : ℝ :=
  tailCoeff b.t * y ^ 2 + 2 * ((b.l : ℝ) - D) * y + b.cp - b.cn

/-- Branch `b` dominates the potential at the knot `(a,u)`. -/
def Branch.over (b : Branch) (D : ℕ) (p : ℕ × ℕ) : Bool :=
  !b.t && decide (p.2 + 2 * D * p.1 + b.cn ≤ 2 * b.l * p.1 + b.cp)

def Branch.overTail (b : Branch) (D s : ℕ) (p : ℕ × ℕ) : Bool :=
  b.t && decide (25 * s + 50 * D ≤ 50 * b.l + 8 * p.1) &&
    decide (25 * p.2 + 50 * D * p.1 + 25 * b.cn ≤ 4 * p.1 ^ 2 + 50 * b.l * p.1 + 25 * b.cp)

def coverOk (D s : ℕ) : List (ℕ × ℕ) → List Branch → Bool
  | p :: q :: R, b :: bs => decide (p.1 < q.1) && b.over D p && b.over D q && coverOk D s (q :: R) bs
  | [p], [b] => b.overTail D s p
  | _, _ => false

theorem cover_spec (D s : ℕ) : ∀ (K : List (ℕ × ℕ)) (bs : List Branch), coverOk D s K bs = true →
    ∀ z : ℝ, (∀ p ∈ K.head?, (p.1 : ℝ) ≤ z) → ∃ b ∈ bs, potR s K z ≤ b.val D z
  | [], _, h, _, _ => by simp [coverOk] at h
  | [p], [], h, _, _ => by simp [coverOk] at h
  | [p], _ :: _ :: _, h, _, _ => by simp [coverOk] at h
  | _ :: _ :: _, [], h, _, _ => by simp [coverOk] at h
  | [(a, u)], [b], h, z, hz => by
    simp only [coverOk, Branch.overTail, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hz' : (a : ℝ) ≤ z := by simpa using hz
    refine ⟨b, by simp, ?_⟩
    have h2' : (25 * s + 50 * D : ℝ) ≤ 50 * b.l + 8 * a := by exact_mod_cast h2
    have h3' : (25 * u + 50 * D * a + 25 * b.cn : ℝ) ≤ 4 * a ^ 2 + 50 * b.l * a + 25 * b.cp := by
      exact_mod_cast h3
    simp only [potR, Branch.val, tailCoeff, h1, ite_true]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 h2') (sub_nonneg.2 hz')]
  | (a, u) :: (c, v) :: R, b :: bs, h, z, hz => by
    simp only [coverOk, Branch.over, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hac, h1, h2⟩, h3, h4⟩, h5⟩ := h
    have hz' : (a : ℝ) ≤ z := by simpa using hz
    by_cases hc : z ≤ c
    · refine ⟨b, by simp, ?_⟩
      have hac' : (0 : ℝ) < (c : ℝ) - a := by
        have : (a : ℝ) < c := by exact_mod_cast hac
        linarith
      have h2' : (u + 2 * D * a + b.cn : ℝ) ≤ 2 * b.l * a + b.cp := by exact_mod_cast h2
      have h4' : (v + 2 * D * c + b.cn : ℝ) ≤ 2 * b.l * c + b.cp := by exact_mod_cast h4
      simp only [potR, Branch.val, tailCoeff, h1, hc, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      have e : (u : ℝ) + ((v : ℝ) - u) / ((c : ℝ) - a) * (z - a) =
          (u * (c - z) + v * (z - a)) / (c - a) := by field_simp; ring
      rw [e, div_le_iff₀ hac']
      nlinarith [mul_le_mul_of_nonneg_right h2' (sub_nonneg.2 hc),
        mul_le_mul_of_nonneg_right h4' (sub_nonneg.2 hz')]
    · obtain ⟨b', hb', hv⟩ := cover_spec D s ((c, v) :: R) bs h5 z (by simpa using (not_le.1 hc).le)
      exact ⟨b', List.mem_cons_of_mem _ hb', by simpa [potR, hc] using hv⟩

/-- `A z² + B z + C ≤ den (W + pot z)` at every knot, plus a discriminant test on the tail. -/
def belowOk (den A B C W s : ℕ) : List (ℕ × ℕ) → Bool
  | [(a, u)] => Nat.ble (A * a * a + B * a + C) (den * (W + u)) &&
      Nat.ble (25 * A) (4 * den) &&
      Nat.ble (25 * (2 * A * a + B - den * s) ^ 2)
        (4 * (4 * den - 25 * A) * (den * (W + u) - (A * a * a + B * a + C)))
  | (a, u) :: p :: R => Nat.ble (A * a * a + B * a + C) (den * (W + u)) && Nat.blt a p.1 &&
      belowOk den A B C W s (p :: R)
  | [] => false

theorem belowOk_head (den A B C W s : ℕ) (a u : ℕ) (R : List (ℕ × ℕ))
    (h : belowOk den A B C W s ((a, u) :: R) = true) :
    (A * a ^ 2 + B * a + C : ℝ) ≤ den * (W + u) := by
  have : A * a * a + B * a + C ≤ den * (W + u) := by
    cases R <;> simp only [belowOk, Bool.and_eq_true, Nat.ble_eq] at h <;> tauto
  have h' : (A * a * a + B * a + C : ℝ) ≤ den * (W + u) := by exact_mod_cast this
  nlinarith

theorem below_spec (den A B C W s : ℕ) : ∀ K : List (ℕ × ℕ), belowOk den A B C W s K = true →
    ∀ z : ℝ, (∀ p ∈ K.head?, (p.1 : ℝ) ≤ z) →
      (A * z ^ 2 + B * z + C : ℝ) ≤ den * (W + potR s K z)
  | [], h, _, _ => by simp [belowOk] at h
  | [(a, u)], h, z, hz => by
    have h0 := belowOk_head _ _ _ _ _ _ _ _ _ h
    simp only [belowOk, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hz' : (a : ℝ) ≤ z := by simpa using hz
    have h2' : (25 * A : ℝ) ≤ 4 * den := by exact_mod_cast h2
    have h3' : (25 * ((2 * A * a + B - den * s : ℕ) : ℝ) ^ 2) ≤
        4 * (4 * den - 25 * A) * (den * (W + u) - (A * a * a + B * a + C)) := by
      have := (Nat.cast_le (α := ℝ)).2 h3
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2] at this
      push_cast at this ⊢
      exact this
    have hs : (2 * A * a + B - den * s : ℝ) ≤ ((2 * A * a + B - den * s : ℕ) : ℝ) := by
      have : 2 * A * a + B ≤ (2 * A * a + B - den * s) + den * s := by omega
      have h' : (2 * A * a + B : ℝ) ≤ ((2 * A * a + B - den * s : ℕ) : ℝ) + den * s := by
        exact_mod_cast this
      linarith
    set σ : ℝ := ((2 * A * a + B - den * s : ℕ) : ℝ)
    have ht : (0 : ℝ) ≤ z - a := by linarith
    simp only [potR]
    have key : 0 ≤ (den * (W + u) - (A * a * a + B * a + C) : ℝ) - σ * (z - a) +
        (4 * den - 25 * A) / 25 * (z - a) ^ 2 := by
      rcases (sub_nonneg.2 h2').eq_or_lt with hk | hk
      · rw [← hk] at h3' ⊢
        have hσ : σ = 0 := by nlinarith [sq_nonneg σ]
        rw [hσ]; nlinarith
      · set κ : ℝ := 4 * den - 25 * A
        have : 0 ≤ 4 * κ * ((den * (W + u) - (A * a * a + B * a + C) : ℝ) - σ * (z - a) +
            κ / 25 * (z - a) ^ 2) := by
          nlinarith [sq_nonneg (2 * κ * (z - a) - 25 * σ)]
        exact nonneg_of_mul_nonneg_right this (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hs ht]
  | (a, u) :: (c, v) :: R, h, z, hz => by
    have h0 := belowOk_head _ _ _ _ _ _ _ _ _ h
    simp only [belowOk, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨-, h2⟩, h3⟩ := h
    have hac : (0 : ℝ) < (c : ℝ) - a := by
      have : a < c := by simpa using h2
      have : (a : ℝ) < c := by exact_mod_cast this
      linarith
    have hz' : (a : ℝ) ≤ z := by simpa using hz
    by_cases hc : z ≤ c
    · have h1 := belowOk_head _ _ _ _ _ _ _ _ _ h3
      simp only [potR, hc, ite_true]
      have e : (den : ℝ) * (W + (u + ((v : ℝ) - u) / ((c : ℝ) - a) * (z - a))) =
          (den * (W + u) * (c - z) + den * (W + v) * (z - a)) / (c - a) := by field_simp; ring
      rw [e, le_div_iff₀ hac]
      have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h0 (sub_nonneg.2 hc),
        mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hz'),
        mul_nonneg hA (mul_nonneg hac.le (mul_nonneg (sub_nonneg.2 hz') (sub_nonneg.2 hc)))]
    · have := below_spec den A B C W s ((c, v) :: R) h3 z (by simpa using (not_le.1 hc).le)
      simpa [potR, hc] using this

end PoissonReserve.Paper1
