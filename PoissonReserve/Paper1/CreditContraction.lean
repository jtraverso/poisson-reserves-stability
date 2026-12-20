module

public import PoissonReserve.Paper1.CapacityStep
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# P3: contraction with private-pin and depth credits (R033, R038, R039)

The potential is `U_a · exp(-(β_a p(A) + α_a))`, with `p(A)` the number of pinned private edges.
The theorem isolates what a recipe must supply at each state: a capacity, a feasible reserve
vector `v`, a shifted capacity `C`, the payment `2 ε n ≤ (C-1) β_{a+1}` and the spending
inequality. The root gains `exp(-α_0)`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Logarithmic comparison of two capacity factors. -/
theorem capacity_factor_exp {C K : ℝ} (hC : 1 < C) (hCK : C ≤ K) :
    1 - 1 / C ≤ (1 - 1 / K) * Real.exp (-((K - C) / K ^ 2)) := by
  have hC0 : 0 < C := by linarith
  have hK1 : 0 < K - 1 := by linarith
  have hK0 : 0 < K := by linarith
  have h1 : (K - C) / K ^ 2 ≤ (K - C) / (C * (K - 1)) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h2 := Real.add_one_le_exp (-((K - C) / (C * (K - 1))))
  have h3 : Real.exp (-((K - C) / (C * (K - 1)))) ≤ Real.exp (-((K - C) / K ^ 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have h4 : 1 - 1 / C = (1 - 1 / K) * (-((K - C) / (C * (K - 1))) + 1) := by
    field_simp; ring
  have h5 : 0 ≤ 1 - 1 / K := by
    have := (div_le_one hK0).2 (by linarith : (1 : ℝ) ≤ K); linarith
  rw [h4]
  exact mul_le_mul_of_nonneg_left (h2.trans h3) h5

/-- Private indicator. -/
def privInd (P : Finset E) (e : E) : ℝ := if e ∈ P then 1 else 0

/-- What a credit recipe supplies at the pinned set `A`, with `n = j - 1 - |A|`. -/
structure CreditState (q : Finset E → ℝ) (P : Finset E) (K β α : ℕ → ℝ) (j : ℕ)
    (A : Finset E) : Prop where
  K_gt : 1 < K A.card
  beta_nonneg : 0 ≤ β (A.card + 1)
  pay : ∃ (κ C ε : ℝ) (v : E → ℝ), 0 < κ ∧ Capacity q A κ ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ (∀ e, 0 ≤ v e) ∧
    (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix q A e f * v f) ≤ privInd P e) ∧
    1 < C ∧ C ≤ K A.card ∧ κ - (2 * ε - ε ^ 2) * (∑ e ∈ Aᶜ, v e) ≤ C ∧
    2 * ε * ((j - 1 - A.card : ℕ) : ℝ) ≤ (C - 1) * β (A.card + 1) ∧
    (β A.card - β (A.card + 1)) * ((A ∩ P).card : ℝ) + (α A.card - α (A.card + 1)) ≤
      ((j - 1 - A.card : ℕ) : ℝ) * ((K A.card - C) / K A.card ^ 2)

theorem credit_step (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (P : Finset E) (K β α : ℕ → ℝ) (j : ℕ)
    (hK : ∀ a, a + 2 ≤ j → 1 ≤ K a)
    (hstate : ∀ A : Finset E, A.card + 2 ≤ j → CreditState q P K β α j A) :
    ContractionStep q j fun A => uniformProduct K j A.card *
      Real.exp (-(β A.card * ((A ∩ P).card : ℝ) + α A.card)) := by
  intro A n hn hA y hy h1
  have hA2 : A.card + 2 ≤ j := by omega
  have hnj : j - 1 - A.card = n := by omega
  obtain ⟨hKa, hβ, κ, C, ε, v, hκ, hcap, hε0, hε1, hv, hMv, hC, hCK, hshift, hpay, hspend⟩ :=
    hstate A hA2
  rw [hnj] at hpay hspend
  set a := A.card with ha
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : ∀ e, 0 ≤ privInd P e := fun e => by unfold privInd; split_ifs <;> norm_num
  have hb1 : ∀ e, privInd P e ≤ 1 := fun e => by unfold privInd; split_ifs <;> norm_num
  obtain ⟨e, he, hye, hc⟩ := exists_weighted_child hκ hcap (fun e => ε * v e)
    (fun e => ε * privInd P e) (fun e => Real.exp (β (a + 1) * privInd P e / n) - 1)
    (fun e => mul_nonneg hε0 (hv e))
    (fun e => (mul_le_of_le_one_right hε0 (hb1 e)).trans hε1)
    (fun e he => by
      have := mul_le_mul_of_nonneg_left (hMv e he) hε0
      refine le_trans (le_of_eq ?_) this
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring)
    hC
    (by
      refine le_trans ?_ hshift
      have h2 : (∑ e ∈ Aᶜ, ε * v e * (ε * privInd P e)) ≤ ε ^ 2 * ∑ e ∈ Aᶜ, v e := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        have := mul_le_mul_of_nonneg_left (hb1 e) (mul_nonneg (sq_nonneg ε) (hv e))
        linarith
      rw [← Finset.mul_sum]
      linarith)
    (fun e _ => by
      have h3 := Real.add_one_le_exp (β (a + 1) * privInd P e / n)
      have h4 : 2 * (ε * privInd P e) ≤ (C - 1) * (β (a + 1) * privInd P e / n) := by
        have h5 := mul_le_mul_of_nonneg_right hpay (hb0 e)
        rw [mul_div_assoc', le_div_iff₀ hn0]
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
    y hy h1
  refine ⟨e, he, hye, ?_⟩
  have heA := Finset.mem_compl.1 he
  have hcard : (insert e A).card = a + 1 := Finset.card_insert_of_notMem heA
  have hp : (((insert e A) ∩ P).card : ℝ) = ((A ∩ P).card : ℝ) + privInd P e := by
    unfold privInd
    by_cases hP : e ∈ P
    · rw [Finset.insert_inter_of_mem hP, Finset.card_insert_of_notMem
        fun h => heA (Finset.mem_inter.1 h).1]
      simp [hP]
    · rw [Finset.insert_inter_of_notMem hP]; simp [hP]
  have hU : 0 ≤ uniformProduct K j (a + 1) := Finset.prod_nonneg fun i hi => by
    have hi' := (Finset.mem_Ico.1 hi).2
    have h1 := hK i (by omega)
    have := (div_le_one (by linarith : (0 : ℝ) < K i)).2 h1
    exact pow_nonneg (by linarith) _
  have hrec : uniformProduct K j a = (1 - 1 / K a) ^ n * uniformProduct K j (a + 1) := by
    unfold uniformProduct
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), hnj]
  simp only [hcard, hp]
  set pA := ((A ∩ P).card : ℝ) with hpA
  have hKf : 0 ≤ 1 - 1 / K a := by
    have := (div_le_one (by linarith : (0 : ℝ) < K a)).2 hKa.le; linarith
  have h6 : childLoad q A y e ≤ (1 - 1 / K a) * Real.exp (-((K a - C) / K a ^ 2)) *
      Real.exp (β (a + 1) * privInd P e / n) := by
    refine hc.trans ?_
    rw [add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (capacity_factor_exp hC hCK) (Real.exp_pos _).le
  have h7 := pow_le_pow_left₀ (childLoad_nonneg q hq A y hy e) h6 n
  have h8 : ((1 - 1 / K a) * Real.exp (-((K a - C) / K a ^ 2)) *
      Real.exp (β (a + 1) * privInd P e / n)) ^ n =
      (1 - 1 / K a) ^ n * Real.exp (β (a + 1) * privInd P e - n * ((K a - C) / K a ^ 2)) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [h8] at h7
  calc uniformProduct K j (a + 1) *
        Real.exp (-(β (a + 1) * (pA + privInd P e) + α (a + 1))) * childLoad q A y e ^ n
      ≤ uniformProduct K j (a + 1) *
          Real.exp (-(β (a + 1) * (pA + privInd P e) + α (a + 1))) *
          ((1 - 1 / K a) ^ n *
            Real.exp (β (a + 1) * privInd P e - n * ((K a - C) / K a ^ 2))) :=
        mul_le_mul_of_nonneg_left h7 (mul_nonneg hU (Real.exp_pos _).le)
    _ = uniformProduct K j a * Real.exp (-(β (a + 1) * (pA + privInd P e) + α (a + 1)) +
          (β (a + 1) * privInd P e - n * ((K a - C) / K a ^ 2))) := by
        rw [hrec, Real.exp_add]; ring
    _ ≤ uniformProduct K j a * Real.exp (-(β a * pA + α a)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_
        · linarith
        · rw [hrec]; exact mul_nonneg (pow_nonneg hKf n) hU

/-- **Credit contraction.** A recipe valid at every state gains `exp(-α_0)` at the root. -/
theorem credit_contraction (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (hq0 : q ∅ = 1) (P : Finset E)
    (K β α : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j) (hβ : β (j - 1) = 0) (hα : α (j - 1) = 0)
    (hstate : ∀ A : Finset E, A.card + 2 ≤ j → CreditState q P K β α j A)
    (hK : ∀ a, a + 2 ≤ j → 1 ≤ K a) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (j.factorial : ℝ) * arrayCoefficient q b j ≤
      (∑ e, b e * q {e}) ^ j * (uniformProduct K j 0 * Real.exp (-α 0)) := by
  have h := contraction_coefficient q hq hq0 j hj _
    (fun A hA => by
      have hA' : A.card = j - 1 := by omega
      simp only [hA', hβ, hα]
      simp [uniformProduct])
    (credit_step q hq P K β α j hK hstate) b hb
  simpa using h

end PoissonReserve.Paper1
