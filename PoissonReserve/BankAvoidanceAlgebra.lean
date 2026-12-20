module

public import PoissonReserve.BankMixedMoments
public import Mathlib.Data.Nat.Choose.Sum


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def bankQ (d : ℝ) (r : ℕ) : ℝ := 1 / bankDenominator d r

@[simp] theorem bankQ_zero (d : ℝ) : bankQ d 0 = 1 := by
  simp [bankQ, bankDenominator]

theorem bankDenominator_succ_left (d : ℝ) (r : ℕ) :
    bankDenominator d (r + 1) = d * bankDenominator (d - 2) r := by
  unfold bankDenominator
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

theorem bankQ_succ_left (d : ℝ) (r : ℕ) :
    bankQ d (r + 1) = (1 / d) * bankQ (d - 2) r := by
  rw [bankQ, bankDenominator_succ_left]
  simp only [one_div, mul_inv_rev, bankQ]
  ring

/-- Ordinary avoidance probability, defined by its exact inclusion–exclusion recurrence. -/
def bankAvoidance (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => bankAvoidance d k - (1 / d) * bankAvoidance (d - 2) k

@[simp] theorem bankAvoidance_zero (d : ℝ) : bankAvoidance d 0 = 1 := rfl

theorem bankAvoidance_succ (d : ℝ) (k : ℕ) :
    bankAvoidance d (k + 1) = bankAvoidance d k - (1 / d) * bankAvoidance (d - 2) k := rfl

theorem bankAvoidance_powerset {E : Type*} (S : Finset E) (d : ℝ) :
    (∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * bankQ d U.card) = bankAvoidance d S.card := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty => simp
  | @insert e S he ih =>
      rw [Finset.sum_powerset_insert he, Finset.card_insert_of_notMem he, bankAvoidance_succ]
      rw [ih]
      have heU : ∀ U ∈ S.powerset, e ∉ U := by
        intro U hU he'
        exact he ((Finset.mem_powerset.mp hU) he')
      have hterm : ∀ U ∈ S.powerset,
          (-1 : ℝ) ^ (insert e U).card * bankQ d (insert e U).card =
            -(1 / d) * ((-1 : ℝ) ^ U.card * bankQ (d - 2) U.card) := by
        intro U hU
        rw [Finset.card_insert_of_notMem (heU U hU), bankQ_succ_left, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih]
      ring

theorem bankAvoidance_binomial (d : ℝ) (k : ℕ) :
    bankAvoidance d k = ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * ((-1 : ℝ) ^ l * bankQ d l) := by
  have h := bankAvoidance_powerset (Finset.univ : Finset (Fin k)) d
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [← h, Finset.sum_powerset]
  apply Finset.sum_congr (by simp)
  intro l _
  simpa only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
    Finset.sum_powersetCard l (Finset.univ : Finset (Fin k))
      (fun j => (-1 : ℝ) ^ j * bankQ d j)

theorem realIndicator_not (p : Prop) : realIndicator (¬p) = 1 - realIndicator p := by
  classical
  by_cases hp : p <;> simp [realIndicator, hp]

theorem realIndicator_avoidance_expansion {E : Type*} (S : Finset E) (A : E → Prop) :
    realIndicator (∀ e ∈ S, ¬A e) =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * realIndicator (∀ e ∈ U, A e) := by
  classical
  rw [← realIndicator_prod]
  simp_rw [realIndicator_not, sub_eq_add_neg]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.prod_neg, realIndicator_prod]

theorem finiteAverage_avoidance_expansion {Ω E : Type*} [Fintype Ω]
    (S : Finset E) (A : E → Ω → Prop) :
    finiteAverage (fun ω => realIndicator (∀ e ∈ S, ¬A e ω)) =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card *
        finiteAverage (fun ω => realIndicator (∀ e ∈ U, A e ω)) := by
  simp_rw [realIndicator_avoidance_expansion]
  rw [finiteAverage_sum]
  apply Finset.sum_congr rfl
  intro U _
  exact finiteAverage_const_mul _ _

def bankAvoids {E V : Type*} (ends : E × Bool ↪ V) (S : Finset E) (σ : BankState V) : Prop :=
  ∀ e ∈ S, bankPartner σ (ends (e, false)) ≠ ends (e, true)

theorem concrete_bank_avoidance {E V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] [Nonempty (BankState V)] (ends : E × Bool ↪ V) (S : Finset E) :
    bankMass (bankAvoids ends S) = bankAvoidance ((Fintype.card V : ℝ) - 1) S.card := by
  rw [← finiteAverage_indicator_bank]
  unfold bankAvoids
  rw [finiteAverage_avoidance_expansion]
  have hm : ∀ U ∈ S.powerset,
      finiteAverage (fun σ => realIndicator
        (∀ e ∈ U, bankPartner σ (ends (e, false)) = ends (e, true))) =
        bankQ ((Fintype.card V : ℝ) - 1) U.card := by
    intro U _
    change finiteAverage (fun σ => realIndicator (bankMatches ends U σ)) = _
    rw [finiteAverage_indicator_bank, concrete_uniformBank_inclusions]
    rfl
  calc
    _ = ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card *
        bankQ ((Fintype.card V : ℝ) - 1) U.card := by
      apply Finset.sum_congr rfl
      intro U hU
      rw [hm U hU]
    _ = _ := bankAvoidance_powerset S _

theorem bankAvoidance_nonneg (n k : ℕ) (hk : k ≤ n) :
    0 ≤ bankAvoidance (2 * (n : ℝ) - 1) k := by
  let ends : Fin k × Bool ↪ Fin n × Bool :=
    ⟨fun p => (Fin.castLE hk p.1, p.2), by
      intro p q hpq
      apply Prod.ext
      · apply Fin.ext
        exact congrArg (fun v : Fin n × Bool => v.1.val) hpq
      · exact congrArg (fun v : Fin n × Bool => v.2) hpq⟩
  have h := bankMass_nonneg (bankAvoids ends Finset.univ)
  rw [concrete_bank_avoidance] at h
  simpa [Fintype.card_prod, Nat.cast_mul, mul_comm] using h

/-- The exact insertion identity. It gives the monotone coupling's numerical consequence
directly from inclusion–exclusion, without postulating any probabilistic inequality. -/
theorem bankAvoidance_add_two (d : ℝ) (k : ℕ) (hd : 2 * (k : ℝ) < d) :
    bankAvoidance (d + 2) (k + 1) = bankAvoidance d (k + 1) +
      (2 * ((k : ℝ) + 1) / (d * (d + 2))) * bankAvoidance (d - 2) k := by
  induction k generalizing d with
  | zero =>
      have hd0 : d ≠ 0 := ne_of_gt (by simpa using hd)
      have hdp : d + 2 ≠ 0 := ne_of_gt (by linarith)
      simp only [bankAvoidance_succ, bankAvoidance_zero, Nat.cast_zero]
      field_simp
      ring
  | succ k ih =>
      have hd0 : 0 < d := by
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
        push_cast at hd
        linarith
      have hdp : 0 < d + 2 := by linarith
      have hdm : 0 < d - 2 := by
        push_cast at hd
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
        linarith
      have hweak : 2 * (k : ℝ) < d := by
        push_cast at hd
        linarith
      have hsmall : 2 * (k : ℝ) < d - 2 := by
        push_cast at hd
        linarith
      have hshift := ih (d - 2) hsmall
      have heq : d - 2 + 2 = d := by ring
      rw [heq] at hshift
      rw [bankAvoidance_succ (d + 2) (k + 1), bankAvoidance_succ d (k + 1), ih d hweak]
      have hplus : d + 2 - 2 = d := by ring
      rw [hplus]
      simp only [hshift, bankAvoidance_succ (d - 2) k]
      push_cast
      field_simp
      ring

theorem bankAvoidance_mono_step (n k : ℕ) (hk : k ≤ n) :
    bankAvoidance (2 * (n : ℝ) - 1) k ≤ bankAvoidance (2 * ((n + 1 : ℕ) : ℝ) - 1) k := by
  cases k with
  | zero => simp
  | succ k =>
      cases n with
      | zero => omega
      | succ n =>
          have hkn : k ≤ n := by omega
          have hnonneg := bankAvoidance_nonneg n k hkn
          have hd : 2 * (k : ℝ) < 2 * (n : ℝ) + 1 := by exact_mod_cast (show 2*k < 2*n+1 by omega)
          have hid := bankAvoidance_add_two (2 * (n : ℝ) + 1) k hd
          have heq : 2 * (n : ℝ) + 1 - 2 = 2 * (n : ℝ) - 1 := by ring
          rw [heq] at hid
          have hcoef : 0 ≤ 2 * ((k : ℝ) + 1) /
              ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1 + 2)) := by positivity
          have hle := mul_nonneg hcoef hnonneg
          push_cast
          convert (show bankAvoidance (2 * (n : ℝ) + 1) (k + 1) ≤
              bankAvoidance (2 * (n : ℝ) + 1 + 2) (k + 1) by linarith) using 1 <;> congr 1 <;> ring

theorem bankAvoidance_mono (n N k : ℕ) (hk : k ≤ n) (hnN : n ≤ N) :
    bankAvoidance (2 * (n : ℝ) - 1) k ≤ bankAvoidance (2 * (N : ℝ) - 1) k := by
  induction N, hnN using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih => exact ih.trans (bankAvoidance_mono_step N k (hk.trans hN))

end PoissonReserve.R019
