import PinnedBand

noncomputable section
namespace ResidualHall.Extension
open PoissonReserve PoissonReserve.R019 Finset Polar
set_option maxHeartbeats 2200000

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The normalized conditional inclusion law, at all proposals. -/
def kept {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X : Ω → Finset E) (A : Finset E) : ℝ :=
  ∑ w, p w * if A ⊆ X w then 1 else 0

omit [Fintype E] in
theorem loss {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X : Ω → Finset E)
    (pos : ∀ w, 0 ≤ p w) (tot : ∑ w, p w = 1)
    {r : ℝ} (reject : ∀ i, 1 - kept p X {i} ≤ r) (A : Finset E) (i : E) :
    kept p X (insert i A) ≤ kept p X A ∧ kept p X A ≤ kept p X (insert i A) + r := by
  have h : kept p X A + kept p X {i} ≤ kept p X (insert i A) + 1 := by
    unfold kept
    conv_rhs => rhs; rw [← tot]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    have := pos w
    by_cases a : A ⊆ X w <;> by_cases b : i ∈ X w <;>
      simp [insert_subset_iff, a, b, singleton_subset_iff]
    linarith
  constructor
  · refine sum_le_sum fun w _ => ?_
    have := pos w
    by_cases a : A ⊆ X w <;> by_cases b : i ∈ X w <;>
      simp [insert_subset_iff, a, b]
    linarith
  · linarith only [h,reject i]

theorem signature (q S : Finset E → ℝ) (z r : ℝ)
    (hz : 0 < z) (hr : 0 ≤ r) (rare : (Fintype.card E:ℝ)*r < 1)
    (pin : ∀ A, q A = z^A.card * S A)
    (one : S ∅ = 1)
    (drop : ∀ A i, S (insert i A) ≤ S A ∧ S A ≤ S (insert i A) + r)
    (j : ℕ) (hj : j+2 ≤ Fintype.card E) : Live q (j+2) ∧ Good q j := by
  have lower (A : Finset E) : 1-A.card*r ≤ S A := by
    induction A using Finset.induction_on with
    | empty => simp [one]
    | @insert i A hi ih =>
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith only [ih,(drop A i).2]
  constructor
  · intro A _
    rw [pin]
    have h : (A.card:ℝ) ≤ Fintype.card E := by exact_mod_cast card_le_univ A
    exact mul_pos (pow_pos hz _) (by linarith only [rare,lower A,mul_le_mul_of_nonneg_right h hr])
  intro A hA
  let d := z^(j+2)
  have hd : 0 < d := pow_pos hz _
  apply (res q A).mp
  apply centered _ (d*(S A - 2*r)) (d*(2*r))
  · have c : Fintype.card (Unpinned A) = (univ \ A).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext i
      simp
    rw [c,card_sdiff_of_subset (subset_univ A),card_univ,hA,Nat.cast_sub (by omega)]
    have lo := lower A
    rw [hA] at lo
    have h : ((Fintype.card E:ℝ)-j)*(2*r) ≤ 2*S A := by linarith
    linarith only [mul_le_mul_of_nonneg_left h hd.le]
  · intro i; simp [sliceH,arrayPartial_repeat]
  · intro i k hn
    have hij : k.val ≠ i.val := fun e => hn (Subtype.ext e.symm)
    have nh : k.val ∉ insert i.val A := by simp [hij,k.property]
    simp only [sliceH,arrayPartial,i.property,nh,ite_false]
    have hs : (insert k.val (insert i.val A)).card = j+2 := by
      rw [card_insert_of_notMem nh,card_insert_of_notMem i.property,hA]
    rw [pin,hs]
    obtain ⟨a,b⟩ := drop A i.val
    obtain ⟨c,e⟩ := drop (insert i.val A) k.val
    rw [← mul_add, sub_add_cancel]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [b,e]) hd.le,
      mul_le_mul_of_nonneg_left (c.trans a) hd.le⟩

variable {s : ℕ} [NeZero s]
abbrev Idx (s : ℕ) := Fin s
def turn (a : Idx s) := (Equiv.addRight a).toEmbedding
def Cyclic (q : Finset (Idx s) → ℝ) := ∀ a T, q (T.map (turn a)) = q T
theorem equal_gradient (q : Finset (Idx s) → ℝ) (cy : Cyclic q) (k : ℕ) (i l : Idx s) :
    arrayIterate (fun _ => 1) q k {i} = arrayIterate (fun _ => 1) q k {l} := by
  have spin (a : Idx s) (A : Finset (Idx s)) :
      arrayIterate (fun _ => 1) q k (A.map (turn a)) = arrayIterate (fun _ => 1) q k A := by
    induction k generalizing A with
    | zero => exact cy a A
    | succ k ih =>
      rw [arrayIterate]
      unfold arrayContraction
      rw [← Equiv.sum_comp (Equiv.addRight a)]
      apply sum_congr rfl
      intro u _
      change (if turn a u ∈ A.map (turn a) then (0:ℝ) else
        1*arrayIterate (fun _ => 1) q k (insert (turn a u) (A.map (turn a)))) = _
      rw [← map_insert,ih]
      simp
  have h := spin (i-l) {l}
  rw [map_singleton,show turn (i-l) l = i by change l + (i-l) = i; abel] at h
  exact h

theorem averaging (q : Finset (Idx s) → ℝ) (cy : Cyclic q)
    (S : Finset (Idx s) → ℝ) (z r : ℝ)
    (hz : 0 < z) (hr : 0 ≤ r) (rare : (s:ℝ)*r < 1)
    (pin : ∀ A, q A = z^A.card * S A)
    (one : S ∅ = 1)
    (drop : ∀ A i, S (insert i A) ≤ S A ∧ S A ≤ S (insert i A) + r)
    (x : Idx s → ℝ) (hx : ∀ i, 0 ≤ x i) (j : ℕ) (hj : j+2 ≤ s) :
    arrayCoefficient q x (j+2) ≤
      ((∑ i, x i)/s)^(j+2) * arrayCoefficient q (fun _ => 1) (j+2) := by
  have hc : Fintype.card (Idx s) = s := Fintype.card_fin _
  rw [← hc] at rare hj
  obtain ⟨a,b⟩ := signature q S z r hz hr rare pin one drop j hj
  have hv := uniform_nonneg q j x hx a hj b (equal_gradient q cy (j+1))
  rw [hc] at hv
  exact hv

theorem abstract_cycle {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X : Ω → Finset (Idx s))
    (pos : ∀ w, 0 ≤ p w) (tot : ∑ w, p w = 1)
    (q : Finset (Idx s) → ℝ) (cy : Cyclic q) (z r : ℝ)
    (hz : 0 < z) (hr : 0 ≤ r) (rare : (s:ℝ)*r < 1)
    (pin : ∀ A, q A = z^A.card * kept p X A)
    (reject : ∀ i, 1 - kept p X {i} ≤ r)
    (x : Idx s → ℝ) (hx : ∀ i, 0 ≤ x i) (j : ℕ) (hj : j+2 ≤ s) :
    arrayCoefficient q x (j+2) ≤
      ((∑ i, x i)/s)^(j+2) * arrayCoefficient q (fun _ => 1) (j+2) :=
  averaging q cy _ z r hz hr rare pin (by simp [kept,tot]) (loss p X pos tot reject) x hx j hj

end ResidualHall.Extension
