module

public import PoissonReserve.PositiveBankPolynomial
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

/-!
# Gate-aware bank factor, algebraic part (P2)

Polynomials are written in `Y = X - 1`, so a polynomial acts on a sequence through its iterated
differences. For the bank sequence these differences are nonnegative in the physical range, and
every comparison in the proof is then coefficientwise.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1
open R019

/-- Iterated forward differences. -/
def diffs (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, r => c r
  | k + 1, r => diffs c k (r + 1) - diffs c k r

/-- The value at `r` of the difference operator `p(Δ)` applied to `c`. -/
def diffEval (c : ℕ → ℝ) (r : ℕ) (p : ℝ[X]) : ℝ := p.sum fun k a => a * diffs c k r

theorem diffEval_add (c : ℕ → ℝ) (r : ℕ) (p q : ℝ[X]) :
    diffEval c r (p + q) = diffEval c r p + diffEval c r q :=
  sum_add_index p q _ (by simp) (by intros; ring)

theorem diffEval_monomial (c : ℕ → ℝ) (r k : ℕ) (a : ℝ) :
    diffEval c r (Polynomial.monomial k a) = a * diffs c k r :=
  sum_monomial_index a _ (by simp)

theorem diffEval_C_mul (c : ℕ → ℝ) (r : ℕ) (a : ℝ) (p : ℝ[X]) :
    diffEval c r (C a * p) = a * diffEval c r p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, diffEval_add, hp, hq, diffEval_add]; ring
  | monomial n b => rw [C_mul_monomial, diffEval_monomial, diffEval_monomial]; ring

theorem diffEval_X_mul (c : ℕ → ℝ) (r : ℕ) (p : ℝ[X]) :
    diffEval c r (X * p) = diffEval c (r + 1) p - diffEval c r p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, diffEval_add, hp, hq, diffEval_add, diffEval_add]; ring
  | monomial n b =>
    rw [X_mul_monomial, diffEval_monomial, diffEval_monomial, diffEval_monomial]
    simp only [diffs]; ring

theorem diffEval_one (c : ℕ → ℝ) (r : ℕ) : diffEval c r 1 = c r := by
  have h := diffEval_monomial c r 0 1
  simpa [diffs] using h

/-- A row with ordinary weight `x` and rescue weight `y` uses `x + y (1+Y)`. -/
theorem diffEval_row (c : ℕ → ℝ) (r : ℕ) (x y : ℝ) (p : ℝ[X]) :
    diffEval c r ((C (x + y) + C y * X) * p) =
      x * diffEval c r p + y * diffEval c (r + 1) p := by
  rw [add_mul, diffEval_add, diffEval_C_mul, mul_assoc, diffEval_C_mul, diffEval_X_mul]; ring

theorem subsetTransform_eq_diffEval {E : Type*} [DecidableEq E] (c : ℕ → ℝ) (x y : E → ℝ)
    (S : Finset E) (r : ℕ) :
    subsetTransform c x y S r = diffEval c r (∏ e ∈ S, (C (x e + y e) + C (y e) * X)) := by
  induction S using Finset.induction_on generalizing r with
  | empty => rw [subsetTransform_empty, Finset.prod_empty, diffEval_one]
  | insert i S hi ih =>
    rw [subsetTransform_insert c x y S i hi, Finset.prod_insert hi, diffEval_row, ih, ih]

/-- Truncation of `diffEval` at degree `J`, at the origin. -/
def diffEvalTrunc (J : ℕ) (c : ℕ → ℝ) (p : ℝ[X]) : ℝ :=
  ∑ k ∈ Finset.range (J + 1), p.coeff k * diffs c k 0

theorem diffEvalTrunc_eq (J : ℕ) (c : ℕ → ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ J) :
    diffEvalTrunc J c p = diffEval c 0 p := by
  unfold diffEval diffEvalTrunc
  rw [sum_over_range' p (by simp) (J + 1) (by omega)]

theorem diffEvalTrunc_C_mul (J : ℕ) (c : ℕ → ℝ) (a : ℝ) (p : ℝ[X]) :
    diffEvalTrunc J c (C a * p) = a * diffEvalTrunc J c p := by
  unfold diffEvalTrunc
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul]; ring

theorem diffEvalTrunc_add (J : ℕ) (c : ℕ → ℝ) (p q : ℝ[X]) :
    diffEvalTrunc J c (p + q) = diffEvalTrunc J c p + diffEvalTrunc J c q := by
  unfold diffEvalTrunc
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_add]; ring

theorem diffEvalTrunc_sum {ι : Type*} (J : ℕ) (c : ℕ → ℝ) (s : Finset ι) (p : ι → ℝ[X]) :
    diffEvalTrunc J c (∑ i ∈ s, p i) = ∑ i ∈ s, diffEvalTrunc J c (p i) := by
  unfold diffEvalTrunc
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [finsetSum_coeff, Finset.sum_mul]

/-- Coefficientwise order in every degree. -/
def PLE (p q : ℝ[X]) : Prop := ∀ k, p.coeff k ≤ q.coeff k

theorem PLE.refl (p : ℝ[X]) : PLE p p := fun _ => le_rfl
theorem PLE.trans {p q r : ℝ[X]} (h : PLE p q) (h' : PLE q r) : PLE p r :=
  fun k => (h k).trans (h' k)
theorem PLE.add {p q p' q' : ℝ[X]} (h : PLE p q) (h' : PLE p' q') : PLE (p + p') (q + q') := by
  intro k; rw [coeff_add, coeff_add]; exact add_le_add (h k) (h' k)
theorem PLE.mul {p p' q q' : ℝ[X]} (h : PLE p p') (h' : PLE q q') (hp : PLE 0 p) (hq : PLE 0 q) :
    PLE (p * q) (p' * q') := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_le_sum fun x _ => mul_le_mul (h _) (h' _) ?_ ?_
  · simpa using hq x.2
  · simpa using (hp x.1).trans (h x.1)
theorem PLE.mul_nonneg {p q : ℝ[X]} (hp : PLE 0 p) (hq : PLE 0 q) : PLE 0 (p * q) := by
  simpa using PLE.mul hp hq (PLE.refl 0) (PLE.refl 0)
theorem PLE.one_nonneg : PLE 0 1 := by
  intro k; rw [coeff_one, coeff_zero]; split_ifs <;> norm_num
theorem PLE.C_nonneg {a : ℝ} (h : 0 ≤ a) : PLE 0 (C a) := by
  intro k; rw [coeff_C, coeff_zero]; split_ifs <;> simp [h]
theorem PLE.C_mono {a b : ℝ} (h : a ≤ b) : PLE (C a) (C b) := by
  intro k; rw [coeff_C, coeff_C]; split_ifs <;> simp [h]
theorem PLE.X_nonneg : PLE 0 X := by
  intro k; rw [coeff_X, coeff_zero]; split_ifs <;> norm_num
theorem PLE.pow_nonneg {p : ℝ[X]} (hp : PLE 0 p) (n : ℕ) : PLE 0 (p ^ n) := by
  induction n with
  | zero => simpa using PLE.one_nonneg
  | succ n ih => rw [pow_succ]; exact PLE.mul_nonneg ih hp
theorem PLE.pow {p q : ℝ[X]} (h : PLE p q) (hp : PLE 0 p) (n : ℕ) : PLE (p ^ n) (q ^ n) := by
  induction n with
  | zero => simpa using PLE.refl 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h (hp.pow_nonneg n) hp
theorem PLE.add_nonneg {p q : ℝ[X]} (hp : PLE 0 p) (hq : PLE 0 q) : PLE 0 (p + q) := by
  simpa using hp.add hq
theorem PLE.prod_nonneg {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (h : ∀ i ∈ s, PLE 0 (p i)) :
    PLE 0 (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PLE.one_nonneg
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_nonneg
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem PLE.prod {ι : Type*} (s : Finset ι) (p q : ι → ℝ[X]) (h0 : ∀ i ∈ s, PLE 0 (p i))
    (h : ∀ i ∈ s, PLE (p i) (q i)) : PLE (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PLE.refl 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi))
      (h0 a (Finset.mem_insert_self a s))
      (PLE.prod_nonneg s p fun i hi => h0 i (Finset.mem_insert_of_mem hi))

theorem diffEvalTrunc_mono (J : ℕ) (c : ℕ → ℝ) (hc : ∀ k ≤ J, 0 ≤ diffs c k 0) {p q : ℝ[X]}
    (h : PLE p q) : diffEvalTrunc J c p ≤ diffEvalTrunc J c q :=
  Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_right (h k) (hc k (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk))

/-! ### The bank sequence has nonnegative differences -/

theorem diffs_recursion (c : ℕ → ℝ) (d : ℝ) (J : ℕ)
    (hc : ∀ r < J, d * (c (r + 1) - c r) = 2 * (r * c (r + 1))) (k : ℕ) :
    ∀ r, r + k + 2 ≤ J → d * diffs c (k + 2) r =
      2 * (r * diffs c (k + 1) (r + 1) + (k + 1) * diffs c k (r + 2)) := by
  induction k with
  | zero =>
    intro r hr
    have h0 := hc r (by omega)
    have h1 := hc (r + 1) (by omega)
    simp only [diffs] at *
    push_cast at *
    linear_combination h1 - h0
  | succ k ih =>
    intro r hr
    have h0 := ih r (by omega)
    have h1 := ih (r + 1) (by omega)
    have e : diffs c (k + 1 + 2) r = diffs c (k + 2) (r + 1) - diffs c (k + 2) r := rfl
    have e1 : diffs c (k + 1 + 1) (r + 1) = diffs c (k + 1) (r + 1 + 1) - diffs c (k + 1) (r + 1) := rfl
    have e2 : diffs c (k + 1) (r + 2) = diffs c k (r + 2 + 1) - diffs c k (r + 2) := rfl
    have e3 : diffs c (k + 1) (r + 1 + 1) = diffs c (k + 1) (r + 2) := rfl
    have e4 : diffs c k (r + 1 + 2) = diffs c k (r + 2 + 1) := rfl
    rw [e, mul_sub, h0, h1, e1, e3, e4, e2]
    push_cast
    ring

theorem diffs_nonneg (c : ℕ → ℝ) (d : ℝ) (J : ℕ) (hd : 0 < d)
    (hc : ∀ r < J, d * (c (r + 1) - c r) = 2 * (r * c (r + 1))) (h0 : ∀ r ≤ J, 0 ≤ c r) (k : ℕ) :
    (∀ r, r + k ≤ J → 0 ≤ diffs c k r) ∧ ∀ r, r + (k + 1) ≤ J → 0 ≤ diffs c (k + 1) r := by
  induction k with
  | zero =>
    refine ⟨fun r hr => h0 r hr, fun r hr => ?_⟩
    have h := hc r (by omega)
    have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (h0 (r + 1) hr)
    refine (mul_nonneg_iff_of_pos_left hd).1 ?_
    change 0 ≤ d * (c (r + 1) - c r)
    linarith
  | succ k ih =>
    refine ⟨ih.2, fun r hr => ?_⟩
    have h := diffs_recursion c d J hc k r (by omega)
    have h1 := ih.2 (r + 1) (by omega)
    have h2 := ih.1 (r + 2) (by omega)
    refine (mul_nonneg_iff_of_pos_left hd).1 ?_
    change 0 ≤ d * diffs c (k + 2) r
    rw [h]
    positivity

theorem rescueBankRho_step (d : ℝ) (j r : ℕ) (hd : 0 < d) (hphys : 2 * (j : ℝ) ≤ d + 1)
    (hr : r < j) : d * (rescueBankRho d (r + 1) - rescueBankRho d r) =
      2 * (r * rescueBankRho d (r + 1)) := by
  have hden := bankDenominator_physical_pos d j r hd hphys hr.le
  have hrj : (r : ℝ) + 1 ≤ j := by exact_mod_cast hr
  have hlast : 0 < d - 2 * r := by linarith
  have hrec : bankDenominator d (r + 1) = bankDenominator d r * (d - 2 * r) :=
    Finset.prod_range_succ _ _
  unfold rescueBankRho
  rw [hrec]
  have := hden.ne'
  have := hlast.ne'
  field_simp
  ring

theorem rescueBankRho_diffs_nonneg (d : ℝ) (j : ℕ) (hd : 0 < d) (hphys : 2 * (j : ℝ) ≤ d + 1) :
    ∀ k ≤ j, 0 ≤ diffs (rescueBankRho d) k 0 := fun k hk =>
  (diffs_nonneg _ d j hd (fun r hr => rescueBankRho_step d j r hd hphys hr)
    (fun r hr => div_nonneg (pow_nonneg hd.le r) (bankDenominator_physical_pos d j r hd hphys hr).le)
    k).1 0 (by omega)

/-! ### The grouped comparator -/

/-- `W_j` of R025, written in `Y = X - 1`: groups of two rows read one closed gate. -/
def gatePoly (α θ : ℝ) (j : ℕ) : ℝ[X] :=
  (1 + C (2 * α * θ) * X + C (α * θ ^ 2) * X ^ 2) ^ (j / 2) * (1 + C (α * θ) * X) ^ (j % 2)

theorem single_nonneg {a : ℝ} (h : 0 ≤ a) : PLE 0 (1 + C a * X) :=
  PLE.one_nonneg.add_nonneg ((PLE.C_nonneg h).mul_nonneg PLE.X_nonneg)

theorem double_nonneg {a b : ℝ} (h : 0 ≤ a) (h' : 0 ≤ b) : PLE 0 (1 + C a * X + C b * X ^ 2) :=
  (single_nonneg h).add_nonneg ((PLE.C_nonneg h').mul_nonneg (PLE.X_nonneg.pow_nonneg 2))

theorem single_mono {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) : PLE (1 + C a * X) (1 + C b * X) :=
  (PLE.refl 1).add ((PLE.C_mono h).mul (PLE.refl X) (PLE.C_nonneg h0) PLE.X_nonneg)

theorem double_mono {a a' b b' : ℝ} (h0 : 0 ≤ a) (h : a ≤ a') (h0' : 0 ≤ b) (h' : b ≤ b') :
    PLE (1 + C a * X + C b * X ^ 2) (1 + C a' * X + C b' * X ^ 2) :=
  (single_mono h0 h).add ((PLE.C_mono h').mul (PLE.refl _) (PLE.C_nonneg h0')
    (PLE.X_nonneg.pow_nonneg 2))

theorem gatePoly_nonneg {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) (j : ℕ) : PLE 0 (gatePoly α θ j) :=
  ((double_nonneg (by positivity) (by positivity)).pow_nonneg _).mul_nonneg
    ((single_nonneg (by positivity)).pow_nonneg _)

theorem gatePoly_mono {α α' θ θ' : ℝ} (hα : 0 ≤ α) (hαα : α ≤ α') (hθ : 0 ≤ θ) (hθθ : θ ≤ θ')
    (j : ℕ) : PLE (gatePoly α θ j) (gatePoly α' θ' j) := by
  have h1 : α * θ ≤ α' * θ' := mul_le_mul hαα hθθ hθ (hα.trans hαα)
  have h2 : α * θ ^ 2 ≤ α' * θ' ^ 2 :=
    mul_le_mul hαα (pow_le_pow_left₀ hθ hθθ 2) (by positivity) (hα.trans hαα)
  exact ((double_mono (by positivity) (by linarith) (by positivity) h2).pow
      (double_nonneg (by positivity) (by positivity)) _).mul
    ((single_mono (by positivity) h1).pow (single_nonneg (by positivity)) _)
    ((double_nonneg (by positivity) (by positivity)).pow_nonneg _)
    ((single_nonneg (by positivity)).pow_nonneg _)

theorem gatePoly_mul_double (α θ : ℝ) (j : ℕ) :
    gatePoly α θ j * (1 + C (2 * α * θ) * X + C (α * θ ^ 2) * X ^ 2) = gatePoly α θ (j + 2) := by
  unfold gatePoly
  rw [show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = j % 2 by omega, pow_succ]
  ring

theorem gatePoly_mul_single {α θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) (j : ℕ) :
    PLE (gatePoly α θ j * (1 + C (α * θ) * X)) (gatePoly α θ (j + 1)) := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · unfold gatePoly
    rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega,
      show 2 * m / 2 = m by omega, show 2 * m % 2 = 0 by omega]
    simpa using PLE.refl _
  · unfold gatePoly
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1) % 2 = 0 by omega,
      show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega, pow_one, pow_zero,
      mul_one, pow_succ, mul_assoc]
    refine (PLE.refl _).mul ?_ ((double_nonneg (by positivity) (by positivity)).pow_nonneg _)
      ((single_nonneg (by positivity)).mul_nonneg (single_nonneg (by positivity)))
    have e : (1 + C (α * θ) * X) * (1 + C (α * θ) * X) =
        (1 + C (2 * α * θ) * X + C (α ^ 2 * θ ^ 2) * X ^ 2 : ℝ[X]) := by
      simp only [C_mul, C_pow, show (C (2 : ℝ) : ℝ[X]) = 2 from rfl]; ring
    rw [e]
    refine double_mono (by positivity) le_rfl (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg θ)

theorem gatePoly_succ {α θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) (j : ℕ) :
    PLE (gatePoly α θ j) (gatePoly α θ (j + 1)) := by
  refine PLE.trans ?_ (gatePoly_mul_single hα hα1 hθ j)
  rw [mul_add, mul_one]
  have h := (PLE.refl (gatePoly α θ j)).add ((gatePoly_nonneg hα hθ j).mul_nonneg
    ((PLE.C_nonneg (mul_nonneg hα hθ)).mul_nonneg PLE.X_nonneg))
  simpa using h

theorem gatePoly_mono_index {α θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) {i j : ℕ}
    (h : i ≤ j) : PLE (gatePoly α θ i) (gatePoly α θ j) := by
  induction j, h using Nat.le_induction with
  | base => exact PLE.refl _
  | succ j _ ih => exact ih.trans (gatePoly_succ hα hα1 hθ j)

/-- A closed-gate group with `k` rows. -/
def gateGroup (α θ : ℝ) (k : ℕ) : ℝ[X] := C (1 - α) + C α * (1 + C θ * X) ^ k

theorem gateGroup_nonneg {α θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) (k : ℕ) :
    PLE 0 (gateGroup α θ k) :=
  (PLE.C_nonneg (by linarith)).add_nonneg
    ((PLE.C_nonneg hα).mul_nonneg ((single_nonneg hθ).pow_nonneg k))

/-- Any groups of sizes at most two are dominated by full pairing (R025, convex step). -/
theorem gateGroup_prod_le {B : Type*} {α θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ)
    (s : Finset B) (k : B → ℕ) (hk : ∀ b ∈ s, k b ≤ 2) :
    PLE (∏ b ∈ s, gateGroup α θ (k b)) (gatePoly α θ (∑ b ∈ s, k b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [gatePoly] using PLE.refl 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, add_comm]
    have hi := ih fun b hb => hk b (Finset.mem_insert_of_mem hb)
    have hm := hi.mul (PLE.refl (gateGroup α θ (k a)))
      (PLE.prod_nonneg s _ fun b _ => gateGroup_nonneg hα hα1 hθ (k b))
      (gateGroup_nonneg hα hα1 hθ (k a))
    refine hm.trans ?_
    have h2 := hk a (Finset.mem_insert_self a s)
    have hC : (C (1 - α) : ℝ[X]) = 1 - C α := by simp
    interval_cases k a
    · rw [show gateGroup α θ 0 = 1 by unfold gateGroup; rw [hC]; ring, mul_one]
      exact PLE.refl _
    · rw [show gateGroup α θ 1 = 1 + C (α * θ) * X by
        unfold gateGroup; rw [hC, C_mul]; ring]
      exact gatePoly_mul_single hα hα1 hθ _
    · rw [show gateGroup α θ 2 = 1 + C (2 * α * θ) * X + C (α * θ ^ 2) * X ^ 2 by
        unfold gateGroup; rw [hC]
        simp only [C_mul, C_pow, show (C (2 : ℝ) : ℝ[X]) = 2 from rfl]; ring, gatePoly_mul_double]
      exact PLE.refl _

end PoissonReserve.Paper1
