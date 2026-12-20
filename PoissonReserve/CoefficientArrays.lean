module

public import PoissonReserve.CoefficientContraction
public import PoissonReserve.FiniteLaw

/-!
# Finite inclusion arrays and repeated coefficient contraction

All arrays are indexed by actual finite subsets. The contraction and the
coefficient sums are definitions; no identity between them is assumed.
-/

@[expose] public section


noncomputable section
open scoped BigOperators

namespace PoissonReserve.R019

variable {E : Type*} [Fintype E] [DecidableEq E]

def arrayContraction (b : E → ℝ) (q : Finset E → ℝ) (A : Finset E) : ℝ :=
  ∑ e, if e ∈ A then 0 else b e * q (insert e A)

def arrayIterate (b : E → ℝ) (q : Finset E → ℝ) : ℕ → Finset E → ℝ
  | 0 => q
  | k + 1 => arrayContraction b (arrayIterate b q k)

def arrayCoefficient (q : Finset E → ℝ) (b : E → ℝ) (j : ℕ) : ℝ :=
  ∑ B : Finset E, if B.card = j then q B * ∏ e ∈ B, b e else 0

def PositiveArrayRank (q : Finset E → ℝ) (K : ℕ) : Prop :=
  (∀ A, A.card ≤ K → 0 < q A) ∧ (∀ A, K < A.card → q A = 0)

omit [Fintype E] [DecidableEq E] in
theorem positiveArrayRank_nonneg (q : Finset E → ℝ) (K : ℕ)
    (hq : PositiveArrayRank q K) (A : Finset E) : 0 ≤ q A := by
  by_cases hA : A.card ≤ K
  · exact (hq.1 A hA).le
  · rw [hq.2 A (by omega)]

theorem arrayContraction_nonneg (b : E → ℝ) (q : Finset E → ℝ)
    (hb : ∀ e, 0 ≤ b e) (hq : ∀ A, 0 ≤ q A) (A : Finset E) :
    0 ≤ arrayContraction b q A := by
  unfold arrayContraction
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact le_refl 0
  · exact mul_nonneg (hb e) (hq _)

theorem arrayContraction_positive_rank (b : E → ℝ) (q : Finset E → ℝ)
    (K : ℕ) (hb : ∀ e, 0 < b e) (hq : PositiveArrayRank q (K + 1))
    (hK : K + 1 ≤ Fintype.card E) :
    PositiveArrayRank (arrayContraction b q) K := by
  constructor
  · intro A hA
    have hex : ∃ e, e ∉ A := by
      by_contra h
      push Not at h
      have hAu : A = Finset.univ := Finset.eq_univ_of_forall h
      have hAc : A.card = Fintype.card E := by rw [hAu, Finset.card_univ]
      omega
    obtain ⟨e, he⟩ := hex
    unfold arrayContraction
    apply Finset.sum_pos'
    · intro f _
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg (hb f).le (positiveArrayRank_nonneg q (K + 1) hq _)
    · refine ⟨e, Finset.mem_univ e, ?_⟩
      simp only [he, ite_false]
      apply mul_pos (hb e)
      apply hq.1
      rw [Finset.card_insert_of_notMem he]
      omega
  · intro A hA
    unfold arrayContraction
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : e ∈ A
    · simp [he]
    · have hc : K + 1 < (insert e A).card := by
        rw [Finset.card_insert_of_notMem he]
        omega
      simp [he, hq.2 _ hc]

def extensionWeight (b : E → ℝ) (A B : Finset E) (k : ℕ) : ℝ :=
  if A ⊆ B ∧ B.card = A.card + k then ∏ e ∈ B \ A, b e else 0

theorem extensionWeight_zero (b : E → ℝ) (A B : Finset E) :
    extensionWeight b A B 0 = if A = B then 1 else 0 := by
  by_cases h : A = B
  · subst B
    simp [extensionWeight]
  · have hn : ¬ (A ⊆ B ∧ B.card = A.card + 0) := by
      rintro ⟨hAB, hc⟩
      apply h
      exact Finset.eq_of_subset_of_card_le hAB (by omega)
    rw [extensionWeight, ite_eq_right hn, ite_eq_right h]

theorem extensionWeight_step (b : E → ℝ) (A B : Finset E) (k : ℕ) :
    (∑ e, if e ∈ A then 0 else b e * extensionWeight b (insert e A) B k) =
      ((k : ℝ) + 1) * extensionWeight b A B (k + 1) := by
  by_cases hAB : A ⊆ B
  · by_cases hc : B.card = A.card + (k + 1)
    · have hpoint : ∀ e,
          (if e ∈ A then 0 else b e * extensionWeight b (insert e A) B k) =
            if e ∈ B \ A then ∏ f ∈ B \ A, b f else 0 := by
        intro e
        by_cases heA : e ∈ A
        · simp [heA]
        · by_cases heB : e ∈ B
          · have hiAB : insert e A ⊆ B := Finset.insert_subset heB hAB
            have hic : B.card = (insert e A).card + k := by
              rw [Finset.card_insert_of_notMem heA]
              omega
            have hdiff : B \ insert e A = (B \ A).erase e := by
              ext f
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              tauto
            have heD : e ∈ B \ A := Finset.mem_sdiff.mpr ⟨heB, heA⟩
            simp only [heA, ite_false, extensionWeight, hiAB, hic, and_self,
              ite_true, heD]
            rw [hdiff]
            exact Finset.mul_prod_erase _ _ heD
          · have hiAB : ¬ insert e A ⊆ B := by
              intro hi
              exact heB (hi (Finset.mem_insert_self e A))
            simp [heA, heB, extensionWeight, hiAB]
      simp_rw [hpoint]
      have hcard : (B \ A).card = k + 1 := by
        rw [Finset.card_sdiff_of_subset hAB]
        omega
      rw [extensionWeight, ite_eq_left ⟨hAB, hc⟩]
      rw [← Finset.sum_filter]
      have hfilter : Finset.univ.filter (fun e => e ∈ B \ A) = B \ A := by ext e; simp
      rw [hfilter, Finset.sum_const, hcard]
      simp [nsmul_eq_mul]
    · have hz : ∀ e, (if e ∈ A then 0 else
          b e * extensionWeight b (insert e A) B k) = 0 := by
        intro e
        by_cases he : e ∈ A
        · simp [he]
        · have hbad : ¬ (insert e A ⊆ B ∧ B.card = (insert e A).card + k) := by
            rintro ⟨_, hcard⟩
            apply hc
            rw [Finset.card_insert_of_notMem he] at hcard
            omega
          rw [ite_eq_right he, extensionWeight, ite_eq_right hbad, mul_zero]
      simp only [hz, Finset.sum_const_zero]
      simp [extensionWeight, hc]
  · have hz : ∀ e, (if e ∈ A then 0 else
        b e * extensionWeight b (insert e A) B k) = 0 := by
      intro e
      have hi : ¬ insert e A ⊆ B := by
        intro h
        exact hAB (Finset.Subset.trans (Finset.subset_insert e A) h)
      simp [extensionWeight, hi]
    simp only [hz, Finset.sum_const_zero]
    simp [extensionWeight, hAB]

theorem arrayIterate_extension_sum (b : E → ℝ) (q : Finset E → ℝ)
    (k : ℕ) (A : Finset E) :
    arrayIterate b q k A = (Nat.factorial k : ℝ) *
      ∑ B : Finset E, q B * extensionWeight b A B k := by
  induction k generalizing A with
  | zero =>
      simp only [arrayIterate, Nat.factorial_zero, Nat.cast_one, one_mul,
        extensionWeight_zero]
      rw [Finset.sum_eq_single A]
      · simp
      · intro B _ hBA
        simp [Ne.symm hBA]
      · simp
  | succ k ih =>
      calc
        arrayIterate b q (k + 1) A =
            ∑ e, ∑ B : Finset E, (Nat.factorial k : ℝ) * q B *
              (if e ∈ A then 0 else b e * extensionWeight b (insert e A) B k) := by
          unfold arrayIterate arrayContraction
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e ∈ A
          · simp [he]
          · simp only [he, ite_false, ih, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro B _
            ring
        _ = ∑ B : Finset E, (Nat.factorial k : ℝ) * q B *
            (((k : ℝ) + 1) * extensionWeight b A B (k + 1)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro B _
          rw [← Finset.mul_sum, extensionWeight_step]
        _ = (Nat.factorial (k + 1) : ℝ) *
            ∑ B : Finset E, q B * extensionWeight b A B (k + 1) := by
          rw [Nat.factorial_succ]
          push_cast
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro B _
          ring

theorem arrayIterate_empty_factorial (b : E → ℝ) (q : Finset E → ℝ) (k : ℕ) :
    arrayIterate b q k ∅ = (Nat.factorial k : ℝ) * arrayCoefficient q b k := by
  rw [arrayIterate_extension_sum]
  congr 1
  unfold arrayCoefficient
  apply Finset.sum_congr rfl
  intro B _
  by_cases hB : B.card = k <;> simp [extensionWeight, hB]

omit [DecidableEq E] in
theorem arrayCoefficient_zero (q : Finset E → ℝ) (b : E → ℝ) :
    arrayCoefficient q b 0 = q ∅ := by
  unfold arrayCoefficient
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro B _ hB
    have hc : B.card ≠ 0 := fun h => hB (Finset.card_eq_zero.mp h)
    simp [hc]
  · simp

theorem arrayCoefficient_one (q : Finset E → ℝ) (b : E → ℝ) :
    arrayCoefficient q b 1 = ∑ e, b e * q {e} := by
  have h := arrayIterate_empty_factorial b q 1
  simpa [arrayIterate, arrayContraction] using h.symm

omit [DecidableEq E] in
theorem arrayCoefficient_eq_powersetCard (q : Finset E → ℝ) (b : E → ℝ) (j : ℕ) :
    arrayCoefficient q b j =
      ∑ B ∈ (Finset.univ : Finset E).powersetCard j, q B * ∏ e ∈ B, b e := by
  have hf : (Finset.univ : Finset E).powersetCard j =
      Finset.univ.filter (fun B : Finset E => B.card = j) := by
    ext B
    simp
  rw [hf, Finset.sum_filter]
  rfl

theorem arrayIterate_positive_rank (b : E → ℝ) (q : Finset E → ℝ)
    (K k : ℕ) (hb : ∀ e, 0 < b e) (hq : PositiveArrayRank q K)
    (hK : K ≤ Fintype.card E) (hk : k ≤ K) :
    PositiveArrayRank (arrayIterate b q k) (K - k) := by
  induction k with
  | zero => simpa [arrayIterate] using hq
  | succ k ih =>
      have hk' : k ≤ K := by omega
      have heq : K - k = (K - (k + 1)) + 1 := by omega
      have hprev : PositiveArrayRank (arrayIterate b q k) ((K - (k + 1)) + 1) := by
        simpa only [heq] using ih hk'
      exact arrayContraction_positive_rank b (arrayIterate b q k)
        (K - (k + 1)) hb hprev (by omega)

end PoissonReserve.R019
