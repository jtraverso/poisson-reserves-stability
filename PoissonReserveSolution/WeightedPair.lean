module

public import PoissonReserve.Paper1.ExamplesP10P12
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019
namespace WeightedPair
open Polynomial
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def bin (n k : ℕ) := if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  unfold bin
  split
  next h => exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)).symm

def score (j a b x y : ℕ) : ℕ :=
  ((List.range (j+1)).map fun i => bin x i * a^i * (bin y (j-i) * b^(j-i))).sum

def cut : ℕ := 8467462375634925211258866055

theorem hit (x y : Fin 25) :
    42 ≤ x.val + 2*y.val →
    cut ≤ 23 * score 15 8 27 x.val y.val + score 16 11 29 x.val y.val := by
  revert x y
  decide +kernel


def oldCut : ℕ := 5371907471888643853735299323921469

theorem hitR3 (x y : Fin 25) :
    42 ≤ x.val + 2*y.val →
    oldCut ≤ 0 * score 15 8 27 x.val y.val + score 16 25 69 x.val y.val := by
  revert x y
  decide +kernel

theorem single (a : ℝ) (n k : ℕ) :
    ((1 + C a * X)^n).coeff k = (n.choose k : ℝ) * a^k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [Nat.choose, coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, ← mul_assoc, coeff_add]
    cases k with
    | zero => simp [ih, coeff_mul_X]
    | succ k =>
      rw [coeff_mul_X, coeff_mul_C, ih, ih, Nat.choose, Nat.cast_add, pow_succ]
      ring

theorem range_eq (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem expandScore (j a b x y : ℕ) :
    (((1 + C (a : ℝ) * X)^x) * ((1 + C (b : ℝ) * X)^y)).coeff j =
      (score j a b x y : ℝ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, score, range_eq]
  simp only [single, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, bin_eq]

variable {E Ω : Type*} [DecidableEq E] [Fintype Ω]

def act (A B : Finset E) (a b : ℕ) (e : E) : ℝ :=
  (if e ∈ A then (a : ℝ) else 0) + (if e ∈ B then (b : ℝ) else 0)

theorem expandAtom (A B S : Finset E) (hd : Disjoint A B) (j a b : ℕ) :
    (∏ e ∈ S, (1 + C (act A B a b e) * X)).coeff j =
    (score j a b (S ∩ A).card (S ∩ B).card : ℝ) := by
  have h (e : E) : 1 + C (act A B a b e) * X =
      (if e ∈ A then 1 + C (a : ℝ) * X else 1) *
      (if e ∈ B then 1 + C (b : ℝ) * X else 1) := by
    by_cases he : e ∈ A
    · simp [act, he, Finset.disjoint_left.mp hd he]
    · by_cases hb : e ∈ B <;> simp [act, he, hb]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_const]
  exact expandScore _ _ _ _ _

theorem expandMass (μ : Ω → ℝ) (M : Ω → Finset E) (A B : Finset E)
    (hd : Disjoint A B) (j a b : ℕ) :
    (generatingPolynomial μ M (act A B a b)).coeff j =
    ∑ ω, μ ω * (score j a b (M ω ∩ A).card (M ω ∩ B).card : ℝ) := by
  simp only [generatingPolynomial, finsetSum_coeff, coeff_C_mul, expandAtom A B _ hd]

theorem eventBound (d m a b : ℕ)
    (test : ∀ x y : Fin 25, 42 ≤ x.val + 2*y.val →
      d ≤ m * score 15 8 27 x.val y.val + score 16 a b x.val y.val)
    (μ : Ω → ℝ) (M : Ω → Finset E) (hp : probabilityWeights μ)
    (A B : Finset E) (hd : Disjoint A B) (hA : A.card = 24) (hB : B.card = 24) :
    (d : ℝ) * eventMass μ (fun ω => 42 ≤ ∑ e ∈ M ω, twoLevelCost A B e) ≤
    (m : ℝ) * (generatingPolynomial μ M (act A B 8 27)).coeff 15 +
    (generatingPolynomial μ M (act A B a b)).coeff 16 := by
  rw [expandMass μ M A B hd, expandMass μ M A B hd, eventMass,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hpw := hp.1 ω
  split
  next h =>
    have hcost (e : E) : twoLevelCost A B e =
        (if e ∈ A then (1 : ℝ) else 0) + (if e ∈ B then (2 : ℝ) else 0) := by
      by_cases he : e ∈ A
      · simp [twoLevelCost, he, Finset.disjoint_left.mp hd he]
      · simp [twoLevelCost, he]
    simp only [hcost, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const,
      nsmul_eq_mul, mul_one, mul_comm _ (2 : ℝ)] at h
    have hx : (M ω ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    have hy : (M ω ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have ok : 42 ≤ (M ω ∩ A).card + 2 * (M ω ∩ B).card := by exact_mod_cast h
    have hn := test ⟨(M ω ∩ A).card, by omega⟩ ⟨(M ω ∩ B).card, by omega⟩ ok
    have hr : (d : ℝ) ≤ (m : ℝ) * (score 15 8 27 (M ω ∩ A).card (M ω ∩ B).card : ℝ) +
        (score 16 a b (M ω ∩ A).card (M ω ∩ B).card : ℝ) := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_right hr hpw).trans_eq (by ring)
  next => rw [mul_zero]; positivity

def budget (j a b : ℕ) : ℝ :=
  (384425 / 72198 * ((a : ℝ) + b)) ^ j / (j.factorial : ℝ) *
    degreeProfile (paper1Target / 48) j

theorem evaluate :
    23 * budget 15 8 27 + budget 16 11 29 < (cut : ℝ) * (99537 / 10^9) := by
  norm_num [budget, degreeProfile, paper1Target, cut, Finset.prod_range_succ, Nat.factorial]

theorem evaluateR3 :
    (↑(0 : ℕ) : ℝ) * budget 15 8 27 + budget 16 25 69 <
      (oldCut : ℝ) * (109462 / 10^9) := by
  norm_num [budget, degreeProfile, paper1Target, oldCut, Finset.prod_range_succ, Nat.factorial]

theorem combine [Fintype E] (d m a b : ℕ)
    (test : ∀ x y : Fin 25, 42 ≤ x.val + 2*y.val →
      d ≤ m * score 15 8 27 x.val y.val + score 16 a b x.val y.val)
    (bound : ℝ) (lt : (m : ℝ) * budget 15 8 27 + budget 16 a b < (d : ℝ) * bound)
    (μ : Ω → ℝ) (M : Ω → Finset E)
    (h : FactorialReserve μ M (paper1Target / 48) 96)
    (hm : ∀ e, marginalMass μ M e = 384425 / 1732752)
    (A B : Finset E) (hd : Disjoint A B) (hA : A.card = 24) (hB : B.card = 24) :
    eventMass μ (fun ω => 42 ≤ ∑ e ∈ M ω, twoLevelCost A B e) < bound := by
  have upper (j a b : ℕ) (hj : j ≤ 96) :
      (generatingPolynomial μ M (act A B a b)).coeff j ≤ budget j a b := by
    have hv : ∀ e, 0 ≤ act A B a b e := by
      intro e
      unfold act
      split_ifs <;> positivity
    have hi : lawIntensity μ M (act A B a b) = 384425 / 72198 * ((a : ℝ) + b) := by
      simp only [lawIntensity, hm, ← Finset.mul_sum, act, Finset.sum_add_distrib,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hA, hB]
      push_cast
      ring
    have z := h.profile _ hv j hj
    rw [hi] at z
    exact z
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ d by positivity)
  exact (eventBound d m a b test μ M h.prob A B hd hA hB).trans_lt
    ((add_le_add (mul_le_mul_of_nonneg_left (upper 15 8 27 (by decide)) (by positivity))
      (upper 16 a b (by decide))).trans_lt lt)

end WeightedPair

universe u
variable {E B R V : Type u} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

/-- Two simultaneous coefficient tests for the same load, without independence. -/
theorem weighted_example_pair (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F₁ F₂ : Finset E) (hdisj : Disjoint F₁ F₂) (h₁ : F₁.card = 24) (h₂ : F₂.card = 24) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 42 ≤ ∑ e ∈ markedPathOutput net emb ω, twoLevelCost F₁ F₂ e) <
        99537 / 10 ^ 9 := by
  have := bankState_nonempty_of_odd_parameter (V := V) 191 hV (by norm_num)
  apply WeightedPair.combine WeightedPair.cut 23 11 29 WeightedPair.hit _
    WeightedPair.evaluate _ _ (cycle_reserve net emb hB hV) _ F₁ F₂ hdisj h₁ h₂
  intro e
  rw [markedPath_marginal_nat net emb 191 hV (by norm_num) 1 e, rescue_marginal_191]

/-- The original single coefficient of revision 3, proved directly. -/
theorem weighted_example_r3 (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F₁ F₂ : Finset E) (hdisj : Disjoint F₁ F₂) (h₁ : F₁.card = 24) (h₂ : F₂.card = 24) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 42 ≤ ∑ e ∈ markedPathOutput net emb ω, twoLevelCost F₁ F₂ e) <
        109462 / 10 ^ 9 := by
  have := bankState_nonempty_of_odd_parameter (V := V) 191 hV (by norm_num)
  apply WeightedPair.combine WeightedPair.oldCut 0 25 69 WeightedPair.hitR3 _
    WeightedPair.evaluateR3 _ _ (cycle_reserve net emb hB hV) _ F₁ F₂ hdisj h₁ h₂
  intro e
  rw [markedPath_marginal_nat net emb 191 hV (by norm_num) 1 e, rescue_marginal_191]


end PoissonReserve.Paper1
end
end
