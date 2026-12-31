import TariffData
import Attainment
import Composition

noncomputable section
namespace ResidualHall.Tariff
open Extension Finset PoissonReserve Private
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem castDrop (n j : ℕ) : (drop n j : ℝ) = ff j n := by
  unfold drop
  rw [listprod]
  induction j with
  | zero => simp [ff]
  | succ j ih =>
    rw [prod_range_succ,Rat.cast_mul,ih]
    unfold ff
    rw [Nat.descFactorial_succ,Nat.cast_mul,mul_comm]
    push_cast
    rfl

theorem castCount (n : ℕ) : (count n : ℝ) = meanN n := by
  unfold count CycleBonus.mu meanN
  push_cast
  ring

theorem castCommon (n j : ℕ) : (common n j : ℝ) = capN n best j := by
  have hb : (CycleBonus.C:ℝ) = best := by norm_num [CycleBonus.C,best]
  unfold common capN degreeProfile
  rw [listprod,Rat.cast_mul,Rat.cast_pow,castCount]
  push_cast
  rw [hb]

theorem castConv (m j : ℕ) : (conv m j : ℝ) = Mix.coeff M m j := by
  induction m generalizing j with
  | zero => by_cases h : j = 0 <;> simp [conv,Mix.coeff,Mix.expect,Mix.mark,h]
  | succ m ih =>
    rw [Mix.coeff_step]
    cases m with
    | zero =>
      simp only [conv,Mix.expect,Nat.add_zero,Mix.mark]
      by_cases h : j ≤ 48
      · rw [ite_eq_left h,sum_eq_single j]
        · simp [M]
        · intro i _ ne; simp [Ne.symm ne]
        · intro he; exact (he (mem_range.mpr (by omega))).elim
      · rw [ite_eq_right h,sum_eq_zero]
        · simp
        intro i hi
        have := mem_range.mp hi
        simp [show j ≠ i by omega]
    | succ m =>
      rw [conv,listsum]
      push_cast
      apply sum_congr rfl
      intro i _
      by_cases h : i ≤ j
      · have he : (fun t => Mix.mark j (i+t)) = Mix.mark (j-i) := by
          funext t
          simp only [Mix.mark,show j=i+t ↔ j-i=t by omega]
        simp only [ite_eq_left h,he,ih,Rat.cast_mul]
        rfl
      · have he : (fun t => Mix.mark j (i+t)) = fun _ => 0 := by
          funext t
          simp [Mix.mark,show j≠i+t by omega]
        simp [h,he,Mix.zero]

def envelope (m j : ℕ) := (j.factorial:ℝ)*A m j

theorem castExact (m j : ℕ) : (exactCap m j : ℝ) = envelope m j := by
  unfold exactCap envelope CycleArithmetic.fac A
  rw [listprod,← Nat.factorial_eq_prod_range_add_one,Rat.cast_mul,castConv]
  simp

def Side (n L : ℕ) (B : ℕ → ℝ) (budget : ℝ) (win : Bool) :=
  ∃ v, Both n L (meanN n) B v ∧ (if win then v < budget else budget < v)

theorem fromTest {n L a i : ℕ} {b : ℚ} {win : Bool}
    {Q : ℕ → ℚ} {B : ℕ → ℝ}
    (hl : L ≤ n) (ha : a+2 ≤ L) (hi : 2 ≤ i) (hi' : i ≤ L) (hc : L-1 ≤ 2*(i-1))
    (cast : ∀ j, (Q j : ℝ) = B j)
    (nn : ∀ j, L < j → j ≤ n → 0 ≤ B j)
    (ok : test n L a i Q b win = true) :
    Side n L B b win := by
  let v := Q i / drop L i
  let y := count n - a - ((L:ℚ)-a)*v
  let x := 1-v-y
  obtain ⟨all,sub⟩ := Bool.and_eq_true_iff.mp ok
  have st : 0 ≤ v ∧ 0 ≤ x ∧ 0 ≤ y ∧ Q i = v * drop L i ∧
      (if win then v < b else b < v) := of_decide_eq_true all
  obtain ⟨hv,hx,hy,eq,cost⟩ := st
  refine ⟨(v:ℝ),?_,?_⟩
  · refine three_atoms hl ha hi hi' hc (Rat.cast_nonneg.mpr hx) (Rat.cast_nonneg.mpr hy)
      (Rat.cast_nonneg.mpr hv) ?_ ?_ ?_ nn ?_
    · unfold x
      push_cast
      ring
    · unfold x y
      push_cast
      rw [castCount]
      ring
    · rw [← cast i,eq,Rat.cast_mul,castDrop]
    intro j hj hj'
    have r : x*drop a j+y*drop (a+1) j+v*drop L j ≤ Q j :=
      of_decide_eq_true (List.all_eq_true.mp sub j (List.mem_range.mpr (by omega))) hj
    have t := (Rat.cast_le (K:=ℝ)).mpr r
    simp only [Rat.cast_add,Rat.cast_mul,castDrop,cast] at t
    exact t
  · split at cost <;> rename_i h <;> simp [h] <;> exact Rat.cast_lt.mpr cost

theorem bothSides {m L a i : ℕ} {b : ℚ} {win : Bool}
    (hm : 0 < m) (hl : L ≤ 48*m) (ha : a+2 ≤ L)
    (hi : 2 ≤ i) (hi' : i ≤ L) (hc : L-1 ≤ 2*(i-1))
    (ok : both m L a i b win = true) :
    Side (48*m) L (capN (48*m) best) b win ∧ Side (48*m) L (envelope m) b win := by
  obtain ⟨c,e⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · refine fromTest hl ha hi hi' hc (castCommon _) ?_ c
    intro j _ hj
    have hn : (0:ℝ) < ↑(48*m) := by positivity
    unfold capN degreeProfile
    refine mul_nonneg (by unfold meanN; positivity) (prod_nonneg fun i h => sub_nonneg.mpr ?_)
    rw [← mul_div_assoc,div_le_one hn]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg i) (by norm_num [best])).trans
      (by exact_mod_cast (mem_range.mp h).le.trans hj)
  · refine fromTest hl ha hi hi' hc (castExact _) ?_ e
    exact fun j _ hj => mul_nonneg (Nat.cast_nonneg _) (A_pos m j hj).le

theorem private48 :
    (Side 48 24 (capN 48 best) (1/5000) true ∧ Side 48 24 (envelope 1) (1/5000) true) ∧
    (Side 48 23 (capN 48 best) (1/5000) false ∧ Side 48 23 (envelope 1) (1/5000) false) := by
  constructor
  · simpa using bothSides (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) single_good
  · simpa using bothSides (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) single_bad

theorem private96 :
    (Side 96 47 (capN 96 best) (7/100000000) true ∧ Side 96 47 (envelope 2) (7/100000000) true) ∧
    (Side 96 46 (capN 96 best) (7/100000000) false ∧ Side 96 46 (envelope 2) (7/100000000) false) := by
  constructor
  · simpa using bothSides (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) double_good
  · simpa using bothSides (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) double_bad

end ResidualHall.Tariff
