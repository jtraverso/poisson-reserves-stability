import LowTable
import ResidualHall.Law
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace ResidualHall.Extension
open Real
set_option maxHeartbeats 2000000
def P (a i : ℕ) : ℝ := (pn a i:ℝ) / pd a i
def T (a h : ℕ) : ℝ := (tn a h:ℝ) / td a h

theorem pp (a i : ℕ) : 0 ≤ P a i := by unfold P; positivity
theorem tp (a h : ℕ) : 0 ≤ T a h := by unfold T; positivity

theorem pdpos (a i : ℕ) (hi : i < a) : 0 < pd a i := by
  induction i with
  | zero => simp [pd]
  | succ i ih => rw [pd]; exact Nat.mul_pos (ih (by omega)) (by omega)

theorem tdpos (a h : ℕ) : 0 < td a h := by
  induction h with
  | zero => simp [td]
  | succ h ih => rw [td]; exact Nat.mul_pos ih (by omega)

theorem pzero (a : ℕ) (ha : 10 ≤ a) :
    P a 0 = 1 - (2*(a:ℝ)-1)/(4*(a+1)^2) := by
  have h : 2*a-1 ≤ 4*(a+1)^2 := by nlinarith [Nat.sub_le (2*a) 1]
  unfold P
  rw [pn,pd,Nat.cast_sub h,Nat.cast_sub (by omega : 1 ≤ 2*a)]
  push_cast
  field_simp

theorem psucc (a i : ℕ) (hi : i+1 < a) :
    P a (i+1) = P a i * (((a:ℝ)-1-i)/(a-1-(i:ℝ)/2)) := by
  unfold P
  rw [pn,pd,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega : i ≤ a-1),Nat.cast_sub (by omega : 1 ≤ a),
    Nat.cast_sub (by omega : i ≤ 2*a-2),Nat.cast_sub (by omega : 2 ≤ 2*a)]
  push_cast
  rw [mul_div_mul_comm]
  congr 1
  have eq : 2*(a:ℝ)-2-i = 2*(a-1-(i:ℝ)/2) := by ring
  rw [eq,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem tsucc (a h : ℕ) :
    T a (h+1) = T a h * (((a:ℝ)+1)/(a+2+(h:ℝ))) := by
  unfold T tn
  rw [pow_succ,td]
  push_cast
  rw [mul_div_mul_comm]

theorem pexp (a i : ℕ) (ha : 128 ≤ a) (hi : i < a) :
    P a i ≤ P a 0 * exp (-((i:ℝ)*(i-1))/(4*a)) := by
  have ap : (128:ℝ) ≤ a := by exact_mod_cast ha
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (i:ℝ)+1 < a := by exact_mod_cast hi
    have ih' := ih (by omega)
    have hn : 0 ≤ (i:ℝ) := by positivity
    have frac : ((a:ℝ)-1-i)/(a-1-(i:ℝ)/2) ≤ exp (-(i:ℝ)/(2*a)) := by
      apply le_trans _ (add_one_le_exp _)
      rw [div_le_iff₀ (by linarith : (0:ℝ) < a-1-(i:ℝ)/2)]
      field_simp
      nlinarith
    rw [psucc a i hi,Nat.cast_succ,
      show -(((i:ℝ)+1)*(i+1-1))/(4*a) =
         -((i:ℝ)*(i-1))/(4*a) + -(i:ℝ)/(2*a) by ring,
      exp_add,← mul_assoc]
    exact mul_le_mul ih' frac (div_nonneg (by linarith) (by linarith))
      (mul_nonneg (pp _ _) (exp_pos _).le)

theorem texp (a h : ℕ) (ha : 128 ≤ a) (hh : h ≤ a) :
    T a h ≤ exp (-((h:ℝ)*(h+1))/(4*a+6)) := by
  have ap : (128:ℝ) ≤ a := by exact_mod_cast ha
  induction h with
  | zero => simp [T,tn,td]
  | succ h ih =>
    have hv : (h:ℝ)+1 ≤ a := by exact_mod_cast hh
    have hn : 0 ≤ (h:ℝ) := by positivity
    have frac : ((a:ℝ)+1)/(a+2+(h:ℝ)) ≤ exp (-((h:ℝ)+1)/(2*a+3)) := by
      apply le_trans _ (add_one_le_exp _)
      rw [div_le_iff₀ (by positivity : (0:ℝ) < a+2+(h:ℝ))]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ h+1 by positivity)]
    rw [tsucc,Nat.cast_succ,
      show -(((h:ℝ)+1)*(h+1+1))/(4*a+6) =
        -((h:ℝ)*(h+1))/(4*a+6) + -((h:ℝ)+1)/(2*a+3) by
          field_simp; ring,
      exp_add]
    exact mul_le_mul (ih (by omega)) frac (by positivity) (exp_pos _).le

theorem decay {a : ℝ} (ha : 128 ≤ a) : exp (-a/20) ≤ 1/(4*a) := by
  have hh : (512:ℝ) ≤ exp (128/20) := by
    calc
      _ ≤ (1/20+1:ℝ)^128 := by norm_num
      _ ≤ (exp (1/20))^128 := pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _
      _ = _ := by rw [← exp_nat_mul]; norm_num
  rw [neg_div,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by linarith)
  rw [show a/20 = 128/20+(a-128)/20 by ring,exp_add]
  have h := mul_le_mul hh (add_one_le_exp ((a-128)/20)) (by linarith) (exp_pos _).le
  linarith

theorem combine {a i : ℕ} (ha : 10 ≤ a) (hi : i < a) : P a i + T a (a-i) ≤ 1 := by
  by_cases h : a < 128
  · have u := List.all_eq_true.mp small_table (a-10) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel ha] at u
    have e := of_decide_eq_true (List.all_eq_true.mp u i (List.mem_range.mpr hi))
    have hp : 0 < (pd a i:ℝ) := by exact_mod_cast pdpos a i hi
    have ht : 0 < (td a (a-i):ℝ) := by exact_mod_cast tdpos a _
    unfold P T
    rw [div_add_div _ _ hp.ne' ht.ne',div_le_iff₀ (mul_pos hp ht),one_mul]
    rw [mul_comm (pd a i : ℝ) (tn a (a-i) : ℝ)]
    exact_mod_cast e
  have aa : (128:ℝ) ≤ a := by exact_mod_cast le_of_not_gt h
  have hn : 0 ≤ (i:ℝ) := by positivity
  have ih : (i:ℝ) < a := by exact_mod_cast hi
  have he := pexp a i (by omega) hi
  have hp : P a 0 + 1/(4*a) ≤ 1 := by
    rw [pzero _ ha]
    field_simp
    nlinarith
  have hr : 0 ≤ 1/(4*(a:ℝ)) := by positivity
  by_cases hmid : 2*(i+2) ≤ a
  · have hh : 2*((i:ℝ)+2) ≤ a := by exact_mod_cast hmid
    have et := texp a (a-i) (by omega) (by omega)
    rw [Nat.cast_sub hi.le] at et
    have top : T a (a-i) ≤ 1/(4*a) := by
      refine et.trans ((exp_le_exp.mpr ?_).trans (decay aa))
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 4*a+6)]
      nlinarith [sq_nonneg ((a:ℝ)-i-(a/2+2)),mul_nonneg
        (show (0:ℝ) ≤ a-i-(a/2+2) by linarith) (show (0:ℝ) ≤ a+4 by positivity)]
    have sm : (0:ℝ) ≤ i*((i:ℝ)-1) := by
      cases i with
      | zero => simp
      | succ i => push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    have g : exp (-((i:ℝ)*(i-1))/(4*a)) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    linarith only [hp,top,he,mul_le_mul_of_nonneg_left g (pp a 0)]
  · have hh : (a:ℝ) < 2*((i:ℝ)+2) := by exact_mod_cast lt_of_not_ge hmid
    have low : P a i ≤ 1/(4*a) := by
      apply he.trans
      apply le_trans (mul_le_of_le_one_left (exp_pos _).le (show P a 0 ≤ 1 by linarith))
      refine (exp_le_exp.mpr ?_).trans (decay aa)
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 4*a)]
      nlinarith [sq_nonneg ((i:ℝ)-(a/2-2)),mul_nonneg
        (show (0:ℝ) ≤ i-(a/2-2) by linarith) (show (0:ℝ) ≤ a-5 by linarith),
        mul_nonneg (show (0:ℝ) ≤ a-128 by linarith) (show (0:ℝ) ≤ a by positivity)]
    have top (k : ℕ) : T a (k+1) ≤ ((a:ℝ)+1)/(a+2) := by
      induction k with
      | zero => simp [T,tn,td]
      | succ k ihk =>
        rw [tsucc]
        exact (mul_le_of_le_one_right (tp _ _) ((div_le_one (by positivity)).mpr
          (by linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]))).trans ihk
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show a-i ≠ 0 by omega)
    rw [hk]
    have g : 1/(4*(a:ℝ)) + (a+1)/(a+2) ≤ 1 := by field_simp; nlinarith
    exact (add_le_add low (top k)).trans g

end ResidualHall.Extension
