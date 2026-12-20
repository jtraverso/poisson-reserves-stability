module

public import PoissonReserve.Paper1.Interface
public import PoissonReserve.Maclaurin
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.BigOperators.Field

/-!
# Composition of reserves over several stages (P11)

Stages may depend on the whole past: the state `S` can store the full history.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1

/-- Coefficientwise comparison through degree `n`. -/
def CoeffLE (n : ℕ) (P Q : ℝ[X]) : Prop := ∀ j ≤ n, P.coeff j ≤ Q.coeff j

def CoeffNonneg (n : ℕ) (P : ℝ[X]) : Prop := ∀ j ≤ n, 0 ≤ P.coeff j

theorem CoeffLE.mul {n : ℕ} {P P' Q Q' : ℝ[X]} (h : CoeffLE n P P') (h' : CoeffLE n Q Q')
    (hP : CoeffNonneg n P') (hQ : CoeffNonneg n Q) : CoeffLE n (P * Q) (P' * Q') := by
  intro j hj
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  exact mul_le_mul (h _ (by omega)) (h' _ (by omega)) (hQ _ (by omega)) (hP _ (by omega))

theorem CoeffNonneg.mul {n : ℕ} {P Q : ℝ[X]} (hP : CoeffNonneg n P) (hQ : CoeffNonneg n Q) :
    CoeffNonneg n (P * Q) := by
  intro j hj
  rw [coeff_mul]
  refine Finset.sum_nonneg fun x hx => ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  exact mul_nonneg (hP _ (by omega)) (hQ _ (by omega))

theorem coeffNonneg_one (n : ℕ) : CoeffNonneg n 1 := by
  intro j _
  rw [coeff_one]
  split_ifs <;> norm_num

theorem coeffNonneg_prod {κ : Type*} (n : ℕ) (T : Finset κ) (Q : κ → ℝ[X])
    (h : ∀ a ∈ T, CoeffNonneg n (Q a)) : CoeffNonneg n (∏ a ∈ T, Q a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using coeffNonneg_one n
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a T)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem coeffNonneg_one_add_X_pow (n m : ℕ) : CoeffNonneg n ((1 + X : ℝ[X]) ^ m) := by
  intro j _
  rw [coeff_one_add_X_pow]
  exact Nat.cast_nonneg _

variable {Ω S : Type*} [Fintype Ω]

/-- `E (1+z)^X`, whose coefficients are the binomial moments of the load `X`. -/
def loadPolynomial (μ : Ω → ℝ) (L : Ω → ℕ) : ℝ[X] := ∑ ω, C (μ ω) * (1 + X) ^ L ω

theorem loadPolynomial_coeff (μ : Ω → ℝ) (L : Ω → ℕ) (j : ℕ) :
    (loadPolynomial μ L).coeff j = ∑ ω, μ ω * ((L ω).choose j : ℝ) := by
  simp [loadPolynomial, coeff_C_mul, coeff_one_add_X_pow]

/-- Conditional generating polynomial of the load of the next `m` stages. -/
def futureLoad (κ : ℕ → S → Ω → ℝ) (next : ℕ → S → Ω → S) (L : ℕ → S → Ω → ℕ) :
    ℕ → ℕ → S → ℝ[X]
  | 0, _, _ => 1
  | m + 1, i, s => ∑ ω, C (κ i s ω) * ((1 + X) ^ L i s ω * futureLoad κ next L m (i + 1) (next i s ω))

variable (κ : ℕ → S → Ω → ℝ) (next : ℕ → S → Ω → S) (L : ℕ → S → Ω → ℕ)

theorem futureLoad_nonneg (n : ℕ) (hκ : ∀ i s ω, 0 ≤ κ i s ω) (m : ℕ) :
    ∀ i s, CoeffNonneg n (futureLoad κ next L m i s) := by
  induction m with
  | zero => exact fun _ _ => coeffNonneg_one n
  | succ m ih =>
    intro i s j hj
    rw [futureLoad, finsetSum_coeff]
    refine Finset.sum_nonneg fun ω _ => ?_
    rw [coeff_C_mul]
    exact mul_nonneg (hκ i s ω) (((coeffNonneg_one_add_X_pow n _).mul (ih _ _)) j hj)

/-- One backward step: a common majorant of the future on the positive transitions. -/
theorem futureLoad_step (n m i : ℕ) (s : S) (hκ : ∀ i s ω, 0 ≤ κ i s ω) (P Q : ℝ[X])
    (hP : CoeffLE n (loadPolynomial (κ i s) (L i s)) P) (hQ0 : CoeffNonneg n Q)
    (hQ : ∀ ω, 0 < κ i s ω → CoeffLE n (futureLoad κ next L m (i + 1) (next i s ω)) Q) :
    CoeffLE n (futureLoad κ next L (m + 1) i s) (P * Q) := by
  have h1 : CoeffLE n (futureLoad κ next L (m + 1) i s)
      (loadPolynomial (κ i s) (L i s) * Q) := by
    intro j hj
    rw [futureLoad, loadPolynomial, Finset.sum_mul, finsetSum_coeff, finsetSum_coeff]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_C_mul]
    rcases (hκ i s ω).eq_or_lt with h0 | hpos
    · simp [← h0]
    · refine mul_le_mul_of_nonneg_left ?_ hpos.le
      exact (CoeffLE.mul (fun _ _ => le_rfl) (hQ ω hpos) (coeffNonneg_one_add_X_pow n _)
        (futureLoad_nonneg κ next L n hκ m _ _)) j hj
  intro j hj
  refine (h1 j hj).trans ?_
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  exact mul_le_mul_of_nonneg_right (hP _ (by omega)) (hQ0 _ (by omega))

/-- Deterministic stage majorants multiply, for stages depending on all the past. -/
theorem futureLoad_le_prod (n : ℕ) (hκ : ∀ i s ω, 0 ≤ κ i s ω) (Q : ℕ → ℝ[X])
    (hQ : ∀ i, CoeffNonneg n (Q i))
    (hL : ∀ i s, CoeffLE n (loadPolynomial (κ i s) (L i s)) (Q i)) (m : ℕ) :
    ∀ i s, CoeffLE n (futureLoad κ next L m i s) (∏ l ∈ Finset.range m, Q (i + l)) := by
  induction m with
  | zero => intro i s j _; simp [futureLoad]
  | succ m ih =>
    intro i s
    have h := futureLoad_step κ next L n m i s hκ (Q i)
      (∏ l ∈ Finset.range m, Q (i + 1 + l)) (hL i s)
      (coeffNonneg_prod n _ _ fun _ _ => hQ _) (fun ω _ => ih (i + 1) (next i s ω))
    rw [Finset.prod_range_succ']
    simpa [mul_comm, add_assoc, add_comm, add_left_comm] using h

theorem binomialPolynomial_coeff (ρ : ℝ) (N j : ℕ) :
    ((1 + C ρ * X : ℝ[X]) ^ N).coeff j = (N.choose j : ℝ) * ρ ^ j := by
  have h := generatingProduct_coeff (Finset.range N) (fun _ => ρ) j
  rw [Finset.prod_const, Finset.card_range] at h
  rw [h]
  have h2 := elementaryCoefficient_constant (Finset.range N) ρ j
  rwa [Finset.card_range] at h2

/-- Adaptive integer budgets spent predictably from `B 0`. -/
theorem futureLoad_adaptive_budget (n : ℕ) (hκ : ∀ i s ω, 0 ≤ κ i s ω) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (N B : ℕ → S → ℕ)
    (hL : ∀ i s, CoeffLE n (loadPolynomial (κ i s) (L i s)) ((1 + C ρ * X) ^ N i s))
    (hN : ∀ i s, N i s ≤ B i s)
    (hB : ∀ i s ω, 0 < κ i s ω → B (i + 1) (next i s ω) + N i s ≤ B i s) (m : ℕ) :
    ∀ i s, CoeffLE n (futureLoad κ next L m i s) ((1 + C ρ * X) ^ B i s) := by
  have hnn : ∀ K : ℕ, CoeffNonneg n ((1 + C ρ * X : ℝ[X]) ^ K) := fun K j _ => by
    rw [binomialPolynomial_coeff]; positivity
  have hmono : ∀ {K K' : ℕ}, K ≤ K' →
      CoeffLE n ((1 + C ρ * X : ℝ[X]) ^ K) ((1 + C ρ * X) ^ K') := fun hK j _ => by
    rw [binomialPolynomial_coeff, binomialPolynomial_coeff]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose j hK) (by positivity)
  induction m with
  | zero =>
    intro i s
    simpa [futureLoad] using hmono (Nat.zero_le (B i s))
  | succ m ih =>
    intro i s
    have h := futureLoad_step κ next L n m i s hκ _ ((1 + C ρ * X) ^ (B i s - N i s)) (hL i s)
      (hnn _) (fun ω hω j hj => (ih (i + 1) (next i s ω) j hj).trans
        (hmono (by have := hB i s ω hω; omega) j hj))
    rwa [← pow_add, Nat.add_sub_of_le (hN i s)] at h

/-- Maclaurin aggregation of the binomial stage profiles. -/
theorem binomialProduct_coeff_le {κ' : Type*} (T : Finset κ') (N : κ' → ℕ) (lam : κ' → ℝ)
    (hN : ∀ a ∈ T, 0 < N a) (hlam : ∀ a ∈ T, 0 ≤ lam a) (j : ℕ) :
    (∏ a ∈ T, (1 + C (lam a / N a) * X : ℝ[X]) ^ N a).coeff j ≤
      ((∑ a ∈ T, N a).choose j : ℝ) *
        ((∑ a ∈ T, lam a) / ((∑ a ∈ T, N a : ℕ) : ℝ)) ^ j := by
  classical
  let U : Finset (Σ _ : κ', ℕ) := T.sigma fun a => Finset.range (N a)
  have hprod : (∏ a ∈ T, (1 + C (lam a / N a) * X : ℝ[X]) ^ N a) =
      ∏ x ∈ U, (1 + C (lam x.1 / N x.1) * X) := by
    rw [Finset.prod_sigma]
    exact Finset.prod_congr rfl fun a _ => by simp
  have hsum : ∑ x ∈ U, lam x.1 / (N x.1 : ℝ) = ∑ a ∈ T, lam a := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a ha => ?_
    have : (N a : ℝ) ≠ 0 := by exact_mod_cast (hN a ha).ne'
    simp; field_simp
  have hcard : U.card = ∑ a ∈ T, N a := by simp [U, Finset.card_sigma]
  have h := maclaurin_finset U (fun x => lam x.1 / (N x.1 : ℝ)) j fun x hx =>
    div_nonneg (hlam _ (Finset.mem_sigma.mp hx).1) (Nat.cast_nonneg _)
  rw [hsum, hcard] at h
  rw [hprod]
  exact (generatingProduct_coeff U _ j).trans_le h

/-- `C_j(1/q)` scaled: the coefficient of `(1+ρz)^q` for a real capacity `q`. -/
def capacityCoeff (ρ q : ℝ) (k : ℕ) : ℝ :=
  ρ ^ k * (∏ a ∈ Finset.range k, (q - a)) / (k.factorial : ℝ)

theorem capacityCoeff_nonneg (ρ q : ℝ) (k n : ℕ) (hρ : 0 ≤ ρ) (hk : k ≤ n + 1) (hq : (n : ℝ) ≤ q) :
    0 ≤ capacityCoeff ρ q k := by
  refine div_nonneg (mul_nonneg (pow_nonneg hρ k) (Finset.prod_nonneg fun a ha => ?_))
    (Nat.cast_nonneg _)
  have : (a : ℝ) ≤ n := by exact_mod_cast (by have := Finset.mem_range.mp ha; omega : a ≤ n)
  linarith

theorem capacityCoeff_eq_profile (lam q : ℝ) (hq : 0 < q) (k : ℕ) :
    capacityCoeff (lam / q) q k = lam ^ k / (k.factorial : ℝ) * degreeProfile (1 / q) k := by
  have h : ∏ a ∈ Finset.range k, (q - (a : ℝ)) = q ^ k * degreeProfile (1 / q) k := by
    rw [degreeProfile, ← Finset.card_range k, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by field_simp
  rw [capacityCoeff, h, div_pow]
  field_simp

theorem descPochhammer_smeval_prod (q : ℝ) (k : ℕ) :
    (descPochhammer ℤ k).smeval q = ∏ a ∈ Finset.range k, (q - a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, Finset.prod_range_succ]
    simp [smeval_sub, smeval_X, smeval_natCast]

theorem capacityCoeff_vandermonde (ρ p q : ℝ) (k : ℕ) :
    ∑ x ∈ Finset.antidiagonal k, capacityCoeff ρ p x.1 * capacityCoeff ρ q x.2 =
      capacityCoeff ρ (p + q) k := by
  have h := Ring.descPochhammer_smeval_add k (Commute.all p q)
  simp only [descPochhammer_smeval_prod] at h
  rw [capacityCoeff, h, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  have hc : (k.factorial : ℝ) = k.choose x.1 * x.1.factorial * x.2.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show x.1 ≤ k by omega)
    rw [show k - x.1 = x.2 by omega] at this
    exact_mod_cast this.symm
  have h1 : (x.1.factorial : ℝ) ≠ 0 := by exact_mod_cast x.1.factorial_ne_zero
  have h2 : (x.2.factorial : ℝ) ≠ 0 := by exact_mod_cast x.2.factorial_ne_zero
  have h3 : (k.choose x.1 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show x.1 ≤ k by omega)).ne'
  have hp : ρ ^ k = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hx']
  rw [hc, hp, capacityCoeff, capacityCoeff]
  field_simp

/-- Truncated capacity polynomial. -/
def capacityPolynomial (n : ℕ) (ρ q : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (capacityCoeff ρ q k)

theorem capacityPolynomial_coeff (n : ℕ) (ρ q : ℝ) (j : ℕ) (hj : j ≤ n) :
    (capacityPolynomial n ρ q).coeff j = capacityCoeff ρ q j := by
  simp [capacityPolynomial, finsetSum_coeff, coeff_monomial, Nat.lt_succ_of_le hj]

theorem capacityProduct_coeff {κ' : Type*} (T : Finset κ') (n : ℕ) (ρ : ℝ) (q : κ' → ℝ) :
    ∀ j ≤ n, (∏ a ∈ T, capacityPolynomial n ρ (q a)).coeff j =
      capacityCoeff ρ (∑ a ∈ T, q a) j := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro j _
    rcases j with _ | j
    · simp [capacityCoeff]
    · simp [capacityCoeff, coeff_one, Finset.prod_range_succ']
  | insert a T ha ih =>
    intro j hj
    rw [Finset.prod_insert ha, Finset.sum_insert ha, coeff_mul, ← capacityCoeff_vandermonde]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_antidiagonal.mp hx
    rw [capacityPolynomial_coeff n ρ _ _ (by omega), ih _ (by omega)]

/-- P11, common rate and real capacities: no rounding in the admissible degrees. -/
theorem futureLoad_common_rate (n : ℕ) (hκ : ∀ i s ω, 0 ≤ κ i s ω) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (q : ℕ → ℝ) (hq : ∀ i, (n : ℝ) ≤ q i)
    (hL : ∀ i s, ∀ j ≤ n + 1, (loadPolynomial (κ i s) (L i s)).coeff j ≤ capacityCoeff ρ (q i) j)
    (m i : ℕ) (s : S) (j : ℕ) (hj : j ≤ n + 1) :
    (futureLoad κ next L m i s).coeff j ≤
      capacityCoeff ρ (∑ l ∈ Finset.range m, q (i + l)) j := by
  have h := futureLoad_le_prod κ next L (n + 1) hκ (fun i => capacityPolynomial (n + 1) ρ (q i))
    (fun i j hj => by
      rw [capacityPolynomial_coeff _ _ _ _ hj]
      exact capacityCoeff_nonneg ρ _ j n hρ hj (hq i))
    (fun i s j hj => by rw [capacityPolynomial_coeff _ _ _ _ hj]; exact hL i s j hj) m i s j hj
  rwa [capacityProduct_coeff _ (n + 1) ρ (fun l => q (i + l)) j hj] at h

end PoissonReserve.Paper1
