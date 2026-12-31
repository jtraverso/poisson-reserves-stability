import GeneralSampler

noncomputable section
namespace ResidualHall.General
open Finset PoissonReserve PoissonReserve.R019
open ResidualHall.Private (project_product)
variable {s : ℕ} [NeZero s]
local notation "I" => (Fin s)
local notation "Bits" => (I → Bool)
set_option maxHeartbeats 2400000

def target (i : I) (a : Bool) : I := if a then i else i-1

def agree (v : Bits) (i : I) (a : Bool) : ℝ :=
  if v (target i a) = a then 2 else 0

theorem row_average (U : Finset I) (v : Bits) :
    (∑ c : Bits, Extension.bitsMass c * ∏ i ∈ U, agree v i (c i)) =
      ∏ i ∈ U, Extension.arrowsAt v i := by
  let f := fun (i : I) (a : Bool) => if i ∈ U then agree v i a else 1
  have h := project_product (fun _ : I => fun _ : Bool => (1/2:ℝ)) f
  have e (c : Bits) : (∏ i, f i (c i)) = ∏ i ∈ U, agree v i (c i) :=
    prod_ite_mem_eq U (fun i => agree v i (c i))
  have u (i : I) : (∑ a, (1/2:ℝ) * f i a) = if i ∈ U then Extension.arrowsAt v i else 1 := by
    by_cases hi : i ∈ U <;> cases h1 : v i <;> cases h2 : v (i-1) <;>
      norm_num [f,Fintype.sum_bool,hi,agree,target,Extension.arrowsAt,h1,h2]
  simp_rw [e,u] at h
  rw [prod_ite_mem_eq] at h
  exact h

theorem direction_average (U : Finset I) (c : Bits) :
    (∑ v : Bits, Extension.bitsMass v * ∏ i ∈ U, agree v i (c i)) =
      realIndicator (Set.InjOn (fun i => target i (c i)) ↑U) := by
  classical
  let g := fun i => target i (c i)
  by_cases h : Set.InjOn g ↑U
  · let V := U.image g
    let b (j : I) := if hj : ∃ i ∈ U, g i = j then c hj.choose else false
    have key (i : I) (hi : i ∈ U) : b (g i) = c i := by
      have e : ∃ a ∈ U, g a = g i := ⟨i,hi,rfl⟩
      unfold b
      rw [dite_eq_left e,h e.choose_spec.1 hi e.choose_spec.2]
    let f (j : I) (a : Bool) : ℝ := if j ∈ V then (if a = b j then 2 else 0) else 1
    have p (v : Bits) : (∏ j, f j (v j)) = ∏ i ∈ U, agree v i (c i) := by
      have r : (∏ j, f j (v j)) = ∏ j ∈ V, (if v j = b j then (2:ℝ) else 0) :=
        prod_ite_mem_eq V (fun j => if v j = b j then (2:ℝ) else 0)
      rw [r,show V = U.image g from rfl,prod_image h]
      refine prod_congr rfl fun i hi => ?_
      rw [key i hi]
      rfl
    have z := project_product (fun _ : I => fun _ : Bool => (1/2:ℝ)) f
    have w (j : I) : ∑ a, (1/2:ℝ) * f j a = 1 := by
      by_cases hj : j ∈ V <;> cases e : b j <;> norm_num [Fintype.sum_bool,f,hj,e]
    simp_rw [p,w] at z
    rw [prod_const_one] at z
    exact z.trans (show (1:ℝ) = realIndicator (Set.InjOn g ↑U) by simp [realIndicator,h])
  · rw [show realIndicator (Set.InjOn (fun i => target i (c i)) ↑U) = 0 from ite_eq_right h]
    refine sum_eq_zero fun v _ => mul_eq_zero_of_right _ ?_
    by_contra ne
    apply h
    have eq (i : I) (hi : i ∈ U) : v (g i) = c i := by
      by_contra hn
      exact ne (prod_eq_zero hi (ite_eq_right hn))
    intro i hi j hj same
    have b : c i = c j := (eq i hi).symm.trans ((congrArg v same).trans (eq j hj))
    change target i (c i) = target j (c j) at same
    rw [b] at same
    cases a : c j <;> simp [target,a] at same <;> exact same

/-- The independent fair direction experiment in Section 5.2. -/
def collisionFree (U : Finset I) :=
  ∑ c : Bits, Extension.bitsMass c *
    realIndicator (Set.InjOn (fun i => target i (c i)) ↑U)

theorem eta_coins (U : Finset I) : Extension.eta U = collisionFree U := by
  unfold Extension.eta collisionFree
  simp_rw [← row_average,← direction_average,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun v _ => mul_left_comm _ _ _
variable (d : ℕ) [hs : Fact (3 ≤ s)] [size : Fact (4*s ≤ d+1)] [odd : Fact (Odd d)]
open Extension
include size odd in
theorem joint_formula (T R : Finset I) (hr : R ⊆ T) :
    ∑ w, rescue d w * rejectEvent d T R w =
      (rate d)^(T.card-R.card) * ∑ U ∈ R.powerset,
        (rate d-1/8)^(R.card-U.card)*(alpha d/16)^U.card*collisionFree U /
          bankDenominator d (R.card+U.card) := by
  simpa only [eta_coins] using equation10 d T R hr

include size odd in
theorem sampler_averaging (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (j : ℕ) (hj : j ≤ s) :
    homogeneousMoment (rescue d) (spent d) j x ≤
      (∑ w, rescue (s:=s) d w * ((spent d w).card.choose j : ℝ)) * ((∑ i, x i)/s)^j := by
  have hd : 4*(s:ℝ)-1 ≤ (d:ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast size.out
  have a := (rescue_cycle (s:=s) hs.out d hd).2 x hx j hj
  have eq : inclusionMass (rescue (s:=s) d) (spent d) =
      privateLaw d (rate d) (rate d-1/8) (alpha d/16) := funext (projected d)
  rw [← eq,arrayCoefficient_inclusionMass,arrayCoefficient_inclusionMass] at a
  conv_rhs => rw [mul_comm]
  simpa only [homogeneousMoment,monomial,prod_const_one,sum_const,
    card_powersetCard,nsmul_eq_mul,mul_one] using a

end ResidualHall.General
