module

public import PoissonReserve.Paper1.ContractionPrinciple

/-!
# P3: capacities, the uniform step and the weighted step

`Capacity q A K` is the copositive bound `(∑y)² ≤ K · yᵀM_A y`. The uniform step is R031 §1, the
shifted capacity and the weighted step are R033 and R035 (general vector form).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The matrix `M_A = 11ᵀ - R_A`, with unit diagonal. -/
def condMatrix (q : Finset E → ℝ) (A : Finset E) (e f : E) : ℝ :=
  if e = f then 1 else 1 - condRatio q A e f

/-- The quadratic form of `M_A` on the unpinned coordinates. -/
def condForm (q : Finset E → ℝ) (A : Finset E) (y : E → ℝ) : ℝ :=
  ∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ, y e * condMatrix q A e f * y f

/-- `K` is a conditional capacity at `A`. -/
def Capacity (q : Finset E → ℝ) (A : Finset E) (K : ℝ) : Prop :=
  ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → (∑ e ∈ Aᶜ, y e) ^ 2 ≤ K * condForm q A y

omit [Fintype E] in
theorem condMatrix_symm (q : Finset E → ℝ) (A : Finset E) (e f : E) :
    condMatrix q A e f = condMatrix q A f e := by
  unfold condMatrix condRatio
  by_cases h : e = f
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Finset.insert_comm e f A,
      mul_comm (q (insert e A))]

/-- Mean child intensity is `1 - yᵀM_A y` on the simplex. -/
theorem sum_childLoad (q : Finset E → ℝ) (A : Finset E) (y : E → ℝ) :
    (∑ e ∈ Aᶜ, y e * childLoad q A y e) = (∑ e ∈ Aᶜ, y e) ^ 2 - condForm q A y := by
  have h : ∀ e ∈ Aᶜ, y e * childLoad q A y e =
      ∑ f ∈ Aᶜ, (y e * y f - y e * condMatrix q A e f * y f) := by
    intro e he
    have hc : (insert e A)ᶜ = (Aᶜ).erase e := by
      ext f; simp only [Finset.mem_compl, Finset.mem_insert, not_or, Finset.mem_erase]
    rw [← Finset.add_sum_erase _ _ he, childLoad, hc, Finset.mul_sum]
    have h0 : y e * y e - y e * condMatrix q A e e * y e = 0 := by simp [condMatrix]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [condMatrix, ite_eq_right (Finset.ne_of_mem_erase hf).symm]; ring
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_sub_distrib]
  rw [condForm, sq, Finset.sum_mul_sum]

theorem condForm_nonneg {q : Finset E → ℝ} {A : Finset E} {K : ℝ} (hK : 0 < K)
    (h : Capacity q A K) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) : 0 ≤ condForm q A y :=
  (mul_nonneg_iff_of_pos_left hK).1 ((sq_nonneg _).trans (h y hy))

theorem Capacity.mono {q : Finset E → ℝ} {A : Finset E} {K K' : ℝ} (hK : 0 < K)
    (h : Capacity q A K) (hKK : K ≤ K') : Capacity q A K' := fun y hy =>
  (h y hy).trans (mul_le_mul_of_nonneg_right hKK (condForm_nonneg hK h y hy))

theorem condForm_shift (q : Finset E → ℝ) (A : Finset E) (x z : E → ℝ) (t : ℝ) :
    condForm q A (fun e => t * x e + z e) =
      t ^ 2 * condForm q A x + 2 * (t * ∑ e ∈ Aᶜ, x e * ∑ f ∈ Aᶜ, condMatrix q A e f * z f) +
        ∑ e ∈ Aᶜ, z e * ∑ f ∈ Aᶜ, condMatrix q A e f * z f := by
  have hsw : (∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ, z e * condMatrix q A e f * x f) =
      ∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ, x e * condMatrix q A e f * z f := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [condMatrix_symm q A f e]; ring
  have e1 : condForm q A (fun e => t * x e + z e) =
      t ^ 2 * condForm q A x + t * (∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ, x e * condMatrix q A e f * z f) +
        t * (∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ, z e * condMatrix q A e f * x f) +
        ∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ, z e * condMatrix q A e f * z f := by
    simp only [condForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∀ u : E → ℝ, (∑ e ∈ Aᶜ, u e * ∑ f ∈ Aᶜ, condMatrix q A e f * z f) =
      ∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ, u e * condMatrix q A e f * z f := fun u => by
    simp only [Finset.mul_sum, mul_assoc]
  rw [e1, hsw, e2 x, e2 z]
  ring

/-- **Shifted capacity** (R033, R035): if `M z ≤ r ≤ 1`, the capacity `K` improves to
`K - 2 ∑ z + ∑ r z` for the discounted mass `∑ (1-r) x`. -/
theorem shifted_capacity {q : Finset E → ℝ} {A : Finset E} {K C : ℝ} (hK : 0 < K)
    (h : Capacity q A K) (z r : E → ℝ) (hz : ∀ e, 0 ≤ z e) (hr1 : ∀ e, r e ≤ 1)
    (hMz : ∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * z f) ≤ r e)
    (hC : 0 < C) (hCK : K - 2 * (∑ e ∈ Aᶜ, z e) + ∑ e ∈ Aᶜ, z e * r e ≤ C)
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (∑ e ∈ Aᶜ, (1 - r e) * x e) ^ 2 ≤ C * condForm q A x := by
  set S := ∑ e ∈ Aᶜ, (1 - r e) * x e with hS
  set Q := condForm q A x with hQ
  have hQ0 : 0 ≤ Q := condForm_nonneg hK h x hx
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => mul_nonneg (by linarith [hr1 e]) (hx e)
  have key : ∀ t : ℝ, 0 ≤ t → 2 * t * S ≤ C + t ^ 2 * Q := by
    intro t ht
    have h1 := h (fun e => t * x e + z e) fun e => add_nonneg (mul_nonneg ht (hx e)) (hz e)
    have hexp := condForm_shift q A x z t
    have hx1 : (∑ e ∈ Aᶜ, x e * ∑ f ∈ Aᶜ, condMatrix q A e f * z f) ≤ ∑ e ∈ Aᶜ, x e * r e :=
      Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hMz e he) (hx e)
    have hz2 : (∑ e ∈ Aᶜ, z e * ∑ f ∈ Aᶜ, condMatrix q A e f * z f) ≤ ∑ e ∈ Aᶜ, z e * r e :=
      Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hMz e he) (hz e)
    have hT : (∑ e ∈ Aᶜ, (t * x e + z e)) = t * (∑ e ∈ Aᶜ, x e) + ∑ e ∈ Aᶜ, z e := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hS' : S = (∑ e ∈ Aᶜ, x e) - ∑ e ∈ Aᶜ, x e * r e := by
      rw [hS, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    set F := condForm q A (fun e => t * x e + z e) with hF
    set T := ∑ e ∈ Aᶜ, (t * x e + z e) with hTd
    have h2 : 2 * T ≤ K + F := by
      have h3 : 0 ≤ K * (K + F - 2 * T) := by nlinarith [sq_nonneg (K - T)]
      linarith [(mul_nonneg_iff_of_pos_left hK).1 h3]
    have h4 := mul_le_mul_of_nonneg_left hx1 ht
    rw [hexp, hT] at h2
    rw [hS']
    linarith
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; nlinarith [mul_nonneg hC.le hQ0]
  · have h5 := key (C / S) (div_nonneg hC.le h0.le)
    have h6 : 2 * (C / S) * S = 2 * C := by field_simp
    have h7 : C ≤ (C / S) ^ 2 * Q := by linarith
    have h8 : C * S ^ 2 ≤ C * (C * Q) := by
      have h9 := mul_le_mul_of_nonneg_right h7 (sq_nonneg S)
      have h10 : (C / S) ^ 2 * Q * S ^ 2 = C * (C * Q) := by field_simp
      linarith
    exact le_of_mul_le_mul_left h8 hC

/-- **Uniform step**: some active child has intensity at most `1 - 1/K`. -/
theorem exists_active_child {q : Finset E → ℝ} {A : Finset E} {K : ℝ} (hK : 0 < K)
    (h : Capacity q A K) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) (h1 : (∑ e ∈ Aᶜ, y e) = 1) :
    ∃ e ∈ Aᶜ, 0 < y e ∧ childLoad q A y e ≤ 1 - 1 / K := by
  by_contra hcon
  push Not at hcon
  have hQ : 1 / K ≤ condForm q A y := by
    have := h y hy
    rw [h1, one_pow] at this
    rwa [div_le_iff₀ hK, mul_comm]
  have hs := sum_childLoad q A y
  rw [h1, one_pow] at hs
  have hlt : (∑ e ∈ Aᶜ, y e * (1 - 1 / K)) < ∑ e ∈ Aᶜ, y e * childLoad q A y e := by
    refine Finset.sum_lt_sum (fun e he => ?_) ?_
    · rcases (hy e).eq_or_lt with h0 | h0
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (hcon e he h0).le (hy e)
    · by_contra hn
      push Not at hn
      have : (∑ e ∈ Aᶜ, y e) ≤ 0 := Finset.sum_nonpos fun e he => by
        by_contra hp
        push Not at hp
        exact absurd (mul_lt_mul_of_pos_left (hcon e he hp) hp) (not_lt.2 (hn e he))
      linarith
  rw [← Finset.sum_mul, h1, one_mul, hs] at hlt
  linarith

/-- **Weighted step**: children discounted by `(1+δ_e)` permit the shifted capacity `C`. -/
theorem exists_weighted_child {q : Finset E → ℝ} {A : Finset E} {K C : ℝ} (hK : 0 < K)
    (h : Capacity q A K) (z r δ : E → ℝ) (hz : ∀ e, 0 ≤ z e) (hr1 : ∀ e, r e ≤ 1)
    (hMz : ∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * z f) ≤ r e)
    (hC : 1 < C) (hCK : K - 2 * (∑ e ∈ Aᶜ, z e) + ∑ e ∈ Aᶜ, z e * r e ≤ C)
    (hpay : ∀ e ∈ Aᶜ, 2 * r e ≤ (C - 1) * δ e)
    (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) (h1 : (∑ e ∈ Aᶜ, y e) = 1) :
    ∃ e ∈ Aᶜ, 0 < y e ∧ childLoad q A y e ≤ (1 - 1 / C) * (1 + δ e) := by
  have hC0 : 0 < C := by linarith
  by_contra hcon
  push Not at hcon
  have hsh := shifted_capacity hK h z r hz hr1 hMz hC0 hCK y hy
  have hs := sum_childLoad q A y
  rw [h1, one_pow] at hs
  have hle : (∑ e ∈ Aᶜ, y e * ((1 - 1 / C) * (1 + δ e))) < ∑ e ∈ Aᶜ, y e * childLoad q A y e := by
    refine Finset.sum_lt_sum (fun e he => ?_) ?_
    · rcases (hy e).eq_or_lt with h0 | h0
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (hcon e he h0).le (hy e)
    · by_contra hn
      push Not at hn
      have : (∑ e ∈ Aᶜ, y e) ≤ 0 := Finset.sum_nonpos fun e he => by
        by_contra hp
        push Not at hp
        exact absurd (mul_lt_mul_of_pos_left (hcon e he hp) hp) (not_lt.2 (hn e he))
      linarith
  set X := ∑ e ∈ Aᶜ, δ e * y e with hX
  set Z := ∑ e ∈ Aᶜ, r e * y e with hZ
  have e1 : (∑ e ∈ Aᶜ, y e * ((1 - 1 / C) * (1 + δ e))) = (1 - 1 / C) * (1 + X) := by
    have : 1 + X = ∑ e ∈ Aᶜ, (y e + δ e * y e) := by rw [Finset.sum_add_distrib, h1]
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have e2 : (∑ e ∈ Aᶜ, (1 - r e) * y e) = 1 - Z := by
    have : 1 - Z = ∑ e ∈ Aᶜ, (y e - r e * y e) := by rw [Finset.sum_sub_distrib, h1]
    rw [this]
    exact Finset.sum_congr rfl fun e _ => by ring
  have e3 : 2 * Z ≤ (C - 1) * X := by
    rw [hX, hZ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have := mul_le_mul_of_nonneg_right (hpay e he) (hy e)
    linarith
  rw [e1, hs] at hle
  rw [e2] at hsh
  have e4 := mul_lt_mul_of_pos_left hle hC0
  have e5 : C * ((1 - 1 / C) * (1 + X)) = (C - 1) * (1 + X) := by field_simp
  rw [e5] at e4
  nlinarith [sq_nonneg Z]

theorem childLoad_nonneg (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (A : Finset E) (y : E → ℝ)
    (hy : ∀ e, 0 ≤ y e) (e : E) : 0 ≤ childLoad q A y e :=
  Finset.sum_nonneg fun f _ => mul_nonneg (hy f)
    (div_nonneg (mul_nonneg (hq _).le (hq _).le) (mul_nonneg (hq _).le (hq _).le))

/-- The R031 product `∏_{i=a}^{j-2} (1-1/K_i)^{j-1-i}`. -/
def uniformProduct (K : ℕ → ℝ) (j a : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ico a (j - 1), (1 - 1 / K i) ^ (j - 1 - i)

/-- **R031 §1.** Capacities depending only on the number of pins give the product bound. -/
theorem uniform_contraction (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (hq0 : q ∅ = 1) (j : ℕ)
    (hj : 1 ≤ j) (K : ℕ → ℝ) (hK : ∀ a, a + 2 ≤ j → 1 ≤ K a)
    (hcap : ∀ A : Finset E, A.card + 2 ≤ j → Capacity q A (K A.card))
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (j.factorial : ℝ) * arrayCoefficient q b j ≤
      (∑ e, b e * q {e}) ^ j * uniformProduct K j 0 := by
  have hnn : ∀ i, i + 2 ≤ j → 0 ≤ 1 - 1 / K i := fun i hi => by
    have h1 := hK i hi
    have := (div_le_one (by linarith : (0 : ℝ) < K i)).2 h1
    linarith
  have hU : ∀ a, 0 ≤ uniformProduct K j a := fun a => Finset.prod_nonneg fun i hi =>
    pow_nonneg (hnn i (by have := (Finset.mem_Ico.1 hi).2; omega)) _
  have h := contraction_coefficient q hq hq0 j hj (fun A => uniformProduct K j A.card)
    (fun A hA => by
      have : j - 1 = A.card := by omega
      simp [uniformProduct, this])
    (fun A n hn hA y hy h1 => by
      have hA2 : A.card + 2 ≤ j := by omega
      have hKp : 0 < K A.card := by linarith [hK _ hA2]
      obtain ⟨e, he, hye, hc⟩ := exists_active_child hKp (hcap A hA2) y hy h1
      refine ⟨e, he, hye, ?_⟩
      beta_reduce
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 he)]
      have hrec : uniformProduct K j A.card =
          (1 - 1 / K A.card) ^ n * uniformProduct K j (A.card + 1) := by
        unfold uniformProduct
        rw [Finset.prod_eq_prod_Ico_succ_bot (by omega)]
        congr 2
        omega
      rw [hrec, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (childLoad_nonneg q hq A y hy e) hc n) (hU _)) b hb
  simpa using h

end PoissonReserve.Paper1
