module

public import PoissonReserve.Paper1.Interface
public import PoissonReserve.BankMaclaurin
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# P9, two banks: counting uniform injections

`agreeSet A f` is the set of injections `R ↪ C` agreeing with `f` on `A`. For `f` injective
on `A`, its cardinality times `(d)_{|A|}` is `(d)_s` (`d = |C|`, `s = |R|`); the proof only
uses the swap of two free columns. The bank lemma bounds the sum over injections of a
product of nonnegative row functions by the independent-column value times `(d)_s/(d)_{|B|}`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1.TwoBanks

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- Injections `R ↪ C` that agree with `f` on `A`. -/
def agreeSet (A : Finset R) (f : R → C) : Finset (R ↪ C) :=
  univ.filter fun σ => ∀ i ∈ A, σ i = f i

theorem mem_agreeSet {A : Finset R} {f : R → C} {σ : R ↪ C} :
    σ ∈ agreeSet A f ↔ ∀ i ∈ A, σ i = f i := by
  simp [agreeSet]

theorem agreeSet_congr {A : Finset R} {f g : R → C} (h : ∀ i ∈ A, f i = g i) :
    agreeSet A f = agreeSet A g := by
  ext σ
  simp only [mem_agreeSet]
  constructor
  · intro hσ i hi
    rw [hσ i hi, h i hi]
  · intro hσ i hi
    rw [hσ i hi, h i hi]

theorem agreeSet_insert {A : Finset R} {f : R → C} {a : R} :
    agreeSet (insert a A) f = (agreeSet A f).filter (fun σ => σ a = f a) := by
  ext σ
  simp only [mem_filter, mem_agreeSet, mem_insert, forall_eq_or_imp]
  tauto

theorem agreeSet_empty (f : R → C) : agreeSet ∅ f = univ := by
  ext σ
  simp [mem_agreeSet]

/-- Swapping two columns outside `f '' A` exchanges the two fibres. -/
theorem card_fibre_swap (A : Finset R) (f : R → C) (a : R) {c c' : C}
    (hc : c ∉ A.image f) (hc' : c' ∉ A.image f) :
    ((agreeSet A f).filter (fun σ => σ a = c)).card =
      ((agreeSet A f).filter (fun σ => σ a = c')).card := by
  have hfc : ∀ i ∈ A, f i ≠ c := fun i hi h => hc (mem_image.mpr ⟨i, hi, h⟩)
  have hfc' : ∀ i ∈ A, f i ≠ c' := fun i hi h => hc' (mem_image.mpr ⟨i, hi, h⟩)
  refine card_bij' (fun σ _ => σ.trans (Equiv.swap c c').toEmbedding)
    (fun σ _ => σ.trans (Equiv.swap c' c).toEmbedding) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_agreeSet] at hσ ⊢
    refine ⟨fun i hi => ?_, ?_⟩
    · simp [hσ.1 i hi, Equiv.swap_apply_of_ne_of_ne (hfc i hi) (hfc' i hi)]
    · simp [hσ.2]
  · intro σ hσ
    simp only [mem_filter, mem_agreeSet] at hσ ⊢
    refine ⟨fun i hi => ?_, ?_⟩
    · simp [hσ.1 i hi, Equiv.swap_apply_of_ne_of_ne (hfc' i hi) (hfc i hi)]
    · simp [hσ.2]
  · intro σ _
    ext i
    simp [Equiv.swap_comm c' c]
  · intro σ _
    ext i
    simp [Equiv.swap_comm c' c]

theorem injOn_insert_of {A : Finset R} {f : R → C} {a : R}
    (hf : Set.InjOn f (insert a A : Finset R)) : Set.InjOn f (A : Set R) :=
  hf.mono (by simp)

/-- One step of the count: fixing one more row divides by the number of free columns. -/
theorem agreeSet_card_step (A : Finset R) (f : R → C) (a : R) (ha : a ∉ A)
    (hf : Set.InjOn f (insert a A : Finset R)) :
    (agreeSet A f).card = (Fintype.card C - A.card) * (agreeSet (insert a A) f).card := by
  have hA : Set.InjOn f (A : Set R) := injOn_insert_of hf
  have hfa : f a ∉ A.image f := by
    intro h
    obtain ⟨i, hi, hfi⟩ := mem_image.mp h
    have := hf (by simp [hi]) (by simp) hfi
    exact ha (this ▸ hi)
  rw [card_eq_sum_card_fiberwise (f := fun σ : R ↪ C => σ a) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  rw [← sum_filter_add_sum_filter_not univ (fun c => c ∈ A.image f)]
  have h1 : ∑ c ∈ univ.filter (fun c => c ∈ A.image f),
      ((agreeSet A f).filter (fun σ => σ a = c)).card = 0 := by
    apply sum_eq_zero
    intro c hc
    rw [card_eq_zero, filter_eq_empty_iff]
    intro σ hσ hσa
    obtain ⟨i, hi, hfi⟩ := mem_image.mp (mem_filter.mp hc).2
    rw [mem_agreeSet] at hσ
    have : σ a = σ i := by rw [hσa, hσ i hi, hfi]
    exact ha (σ.injective this ▸ hi)
  have h2 : ∀ c ∈ univ.filter (fun c => c ∉ A.image f),
      ((agreeSet A f).filter (fun σ => σ a = c)).card = (agreeSet (insert a A) f).card := by
    intro c hc
    rw [card_fibre_swap A f a (mem_filter.mp hc).2 hfa, agreeSet_insert]
  rw [h1, zero_add, sum_congr rfl h2, sum_const, smul_eq_mul]
  congr 1
  have hcompl : univ.filter (fun c => c ∉ A.image f) = (A.image f)ᶜ := by
    ext c
    simp
  rw [hcompl, card_compl, card_image_of_injOn hA]

/-- Number of injections extending an injective partial assignment. -/
theorem agreeSet_card (A : Finset R) (f : R → C) (hf : Set.InjOn f (A : Set R)) :
    (agreeSet A f).card * (Fintype.card C).descFactorial A.card =
      (Fintype.card C).descFactorial (Fintype.card R) := by
  induction A using Finset.induction_on with
  | empty =>
    simp [agreeSet_empty, Fintype.card_embedding_eq]
  | @insert a A ha ih =>
    have hA : Set.InjOn f (A : Set R) := injOn_insert_of hf
    rw [← ih hA, agreeSet_card_step A f a ha hf, card_insert_of_notMem ha,
      Nat.descFactorial_succ]
    ring

theorem card_le_of_injOn (A : Finset R) (f : R → C) (hf : Set.InjOn f (A : Set R)) :
    A.card ≤ Fintype.card C := by
  rw [← card_image_of_injOn hf]
  exact card_le_univ _

/-- Sum over the injections agreeing with `f` on `A` of a product over rows `B`. -/
def bankSum (A : Finset R) (f : R → C) (B : Finset R) (h : R → C → ℝ) : ℝ :=
  ∑ σ ∈ agreeSet A f, ∏ i ∈ B, h i (σ i)

theorem injOn_update_insert {A : Finset R} {f : R → C} {b : R} {c : C} (hbA : b ∉ A)
    (hf : Set.InjOn f (A : Set R)) (hc : c ∉ A.image f) :
    Set.InjOn (Function.update f b c) (insert b A : Finset R) := by
  intro x hx y hy hxy
  simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
  by_cases hxb : x = b
  · by_cases hyb : y = b
    · rw [hxb, hyb]
    · have hyA : y ∈ A := hy.resolve_left hyb
      subst hxb
      rw [Function.update_self, Function.update_of_ne hyb] at hxy
      exact absurd (mem_image.mpr ⟨y, hyA, hxy.symm⟩) hc
  · have hxA : x ∈ A := hx.resolve_left hxb
    by_cases hyb : y = b
    · subst hyb
      rw [Function.update_self, Function.update_of_ne hxb] at hxy
      exact absurd (mem_image.mpr ⟨x, hxA, hxy⟩) hc
    · have hyA : y ∈ A := hy.resolve_left hyb
      rw [Function.update_of_ne hxb, Function.update_of_ne hyb] at hxy
      exact hf hxA hyA hxy

/-- The bank lemma with conditioning on an injective partial assignment. -/
theorem bankSum_le (h : R → C → ℝ) (hh : ∀ i c, 0 ≤ h i c) (B : Finset R) :
    ∀ (A : Finset R) (f : R → C), Disjoint A B → Set.InjOn f (A : Set R) →
      bankSum A f B h * ((Fintype.card C - A.card).descFactorial B.card : ℝ) ≤
        ((agreeSet A f).card : ℝ) * ∏ i ∈ B, ∑ c, h i c := by
  induction B using Finset.induction_on with
  | empty =>
    intro A f _ _
    simp [bankSum]
  | @insert b B hb ih =>
    intro A f hdis hf
    have hbA : b ∉ A := fun hm => Finset.disjoint_left.mp hdis hm (mem_insert_self b B)
    have hdis' : Disjoint (insert b A) B := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hb, Finset.disjoint_of_subset_right (subset_insert b B) hdis⟩
    have hsplit : bankSum A f (insert b B) h =
        ∑ c, h b c * bankSum (insert b A) (Function.update f b c) B h := by
      unfold bankSum
      rw [← sum_fiberwise (agreeSet A f) (fun σ => σ b)]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      have hset : agreeSet (insert b A) (Function.update f b c) =
          (agreeSet A f).filter (fun σ => σ b = c) := by
        rw [agreeSet_insert, Function.update_self,
          agreeSet_congr (f := Function.update f b c) (g := f)
            (fun i hi => Function.update_of_ne (by rintro rfl; exact hbA hi) _ _)]
      rw [hset]
      refine sum_congr rfl fun σ hσ => ?_
      rw [prod_insert hb, (mem_filter.mp hσ).2]
    have hRHS : 0 ≤ ((agreeSet A f).card : ℝ) * ∏ i ∈ insert b B, ∑ c, h i c :=
      mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => sum_nonneg fun c _ => hh i c)
    rw [hsplit, card_insert_of_notMem hb]
    rcases Nat.eq_zero_or_pos (Fintype.card C - A.card) with h0 | hpos
    · rw [h0, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero]
      exact hRHS
    · obtain ⟨n, hn⟩ : ∃ n, Fintype.card C - A.card = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hn, Nat.succ_descFactorial_succ, Nat.cast_mul, sum_mul, prod_insert hb,
        sum_mul, mul_sum]
      refine sum_le_sum fun c _ => ?_
      by_cases hc : c ∈ A.image f
      · have hz : bankSum (insert b A) (Function.update f b c) B h = 0 := by
          unfold bankSum
          apply sum_eq_zero
          intro σ hσ
          exfalso
          obtain ⟨i, hi, hfi⟩ := mem_image.mp hc
          rw [mem_agreeSet] at hσ
          have hib : i ≠ b := fun he => hbA (he ▸ hi)
          have h1 := hσ b (mem_insert_self b A)
          have h2 := hσ i (mem_insert_of_mem hi)
          rw [Function.update_self] at h1
          rw [Function.update_of_ne hib] at h2
          have : σ b = σ i := by rw [h1, h2, hfi]
          exact hib (σ.injective this).symm
        rw [hz]
        simp only [mul_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hh b c)
          (prod_nonneg fun i _ => sum_nonneg fun c _ => hh i c))
      · have hf' := injOn_update_insert hbA hf hc
        have hIH := ih (insert b A) (Function.update f b c) hdis' hf'
        have hm : Fintype.card C - (insert b A).card = n := by
          rw [card_insert_of_notMem hbA]
          omega
        rw [hm] at hIH
        have hcard : (agreeSet A f).card =
            (n + 1) * (agreeSet (insert b A) (Function.update f b c)).card := by
          rw [agreeSet_congr (f := f) (g := Function.update f b c)
            (fun i hi => (Function.update_of_ne (by rintro rfl; exact hbA hi) _ _).symm),
            agreeSet_card_step A _ b hbA hf', ← hn]
        rw [hcard, Nat.cast_mul]
        have hhb := hh b c
        have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc h b c * bankSum (insert b A) (Function.update f b c) B h *
              (((n + 1 : ℕ) : ℝ) * (n.descFactorial B.card : ℝ))
            = h b c * ((n + 1 : ℕ) : ℝ) * (bankSum (insert b A) (Function.update f b c) B h *
                (n.descFactorial B.card : ℝ)) := by ring
          _ ≤ h b c * ((n + 1 : ℕ) : ℝ) *
                (((agreeSet (insert b A) (Function.update f b c)).card : ℝ) *
                  ∏ i ∈ B, ∑ c, h i c) :=
            mul_le_mul_of_nonneg_left hIH (mul_nonneg hhb hn1)
          _ = _ := by push_cast; ring

/-- Unconditioned bank lemma. -/
theorem bank_sum_le (h : R → C → ℝ) (hh : ∀ i c, 0 ≤ h i c) (B : Finset R) :
    (∑ σ : R ↪ C, ∏ i ∈ B, h i (σ i)) * ((Fintype.card C).descFactorial B.card : ℝ) ≤
      ((Fintype.card C).descFactorial (Fintype.card R) : ℝ) * ∏ i ∈ B, ∑ c, h i c := by
  by_cases hR : Nonempty C
  · obtain ⟨c0⟩ := hR
    have h0 := bankSum_le h hh B ∅ (fun _ => c0) (Finset.disjoint_empty_left B) (by simp)
    simpa [bankSum, agreeSet_empty, Fintype.card_embedding_eq] using h0
  · rw [not_nonempty_iff] at hR
    by_cases hRe : IsEmpty R
    · have : B = ∅ := by ext i; exact isEmptyElim i
      subst this
      simp [Fintype.card_embedding_eq]
    · rw [not_isEmpty_iff] at hRe
      obtain ⟨i0⟩ := hRe
      have : IsEmpty (R ↪ C) := ⟨fun σ => isEmptyElim (σ i0)⟩
      simp only [univ_eq_empty, sum_empty, zero_mul]
      have hcard : Fintype.card C = 0 := Fintype.card_eq_zero
      have hR1 : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨i0⟩
      rw [hcard, Nat.descFactorial_eq_zero_iff_lt.mpr hR1]
      simp

/-- Exact count for column-diagonal indicators. -/
theorem bank_sum_indicator (B : Finset R) (g : R → C) :
    (∑ σ : R ↪ C, ∏ i ∈ B, (if σ i = g i then (1 : ℝ) else 0)) = ((agreeSet B g).card : ℝ) := by
  simp_rw [prod_boole]
  unfold agreeSet
  rw [Finset.natCast_card_filter]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp_all

end PoissonReserve.Paper1.TwoBanks
