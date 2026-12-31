import CycleBand
import IntegratedLaw

noncomputable section
namespace ResidualHall.Extension
open PoissonReserve PoissonReserve.R019 PoissonReserve.Paper1 Finset Polar
set_option maxHeartbeats 2400000
variable {s : ℕ} [NeZero s]

def sieve (g : Finset (Idx s) → ℝ) (R A : Finset (Idx s)) :=
  ∑ U ∈ A.powerset, (-1:ℝ)^U.card * g (R ∪ U)

omit [NeZero s] in
theorem step (g : Finset (Idx s) → ℝ) (R A : Finset (Idx s)) (i : Idx s) (hi : i ∉ A) :
    sieve g R (insert i A) = sieve g R A - sieve g (insert i R) A := by
  unfold sieve
  rw [sum_powerset_insert hi,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro U hU
  have u : i ∉ U := fun h => hi (mem_powerset.mp hU h)
  rw [card_insert_of_notMem u,pow_succ,show R ∪ insert i U = insert i R ∪ U by ext; simp]
  ring

omit [NeZero s] in
theorem sieve_bounds (g : Finset (Idx s) → ℝ) (pos : ∀ R, 0 ≤ g R)
    (dec : ∀ R i, i ∉ R → ((s:ℝ)-R.card)*g (insert i R) ≤ g R)
    (A R : Finset (Idx s)) (hd : Disjoint R A) :
    0 ≤ sieve g R A ∧ sieve g R A ≤ g R ∧
    g R - A.card*(g R / ((s:ℝ)-R.card)) ≤ sieve g R A := by
  induction A using Finset.induction_on generalizing R with
  | empty => simp [sieve,pos]
  | @insert i A hi ih =>
    have h : i ∉ R := fun m => disjoint_left.mp hd m (by simp)
    have h' : Disjoint R A := hd.mono_right (subset_insert _ _)
    have ha : Disjoint (insert i R) A := by rw [disjoint_insert_left]; exact ⟨hi,h'⟩
    obtain ⟨_,a,b⟩ := ih R h'
    obtain ⟨c,d,_⟩ := ih _ ha
    have size : (A.card:ℝ)+1 ≤ s-(R.card:ℝ) := by
      rw [le_sub_iff_add_le]
      have u := card_le_univ (R ∪ insert i A)
      rw [card_union_of_disjoint hd,card_insert_of_notMem hi, Fintype.card_fin] at u
      exact_mod_cast (show A.card+1+R.card ≤ s by omega)
    have den : (0:ℝ) < s-(R.card:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) A.card]
    have e : g (insert i R) ≤ g R / ((s:ℝ)-R.card) :=
      (le_div_iff₀ den).mpr (by rw [mul_comm];exact dec R i h)
    rw [step _ _ _ _ hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have l := mul_le_mul_of_nonneg_right size (div_nonneg (pos R) den.le)
    rw [mul_comm (↑s - ↑R.card : ℝ),div_mul_cancel₀ _ den.ne'] at l
    exact ⟨by linarith,by linarith,by linarith⟩

abbrev Spins (s : ℕ) := Idx s → Bool
def bitsMass (v : Spins s) := productChoiceWeight (fun _ _ => (1/2:ℝ)) v
def arrowsAt (v : Spins s) (i : Idx s) : ℝ :=
  (if v (i-1) then 0 else 1) + (if v i then 1 else 0)
def eta (U : Finset (Idx s)) := ∑ v, bitsMass v * ∏ i ∈ U, arrowsAt v i

theorem eta_pos (U : Finset (Idx s)) : 0 ≤ eta U := by
  refine sum_nonneg fun v _ => mul_nonneg (by unfold bitsMass productChoiceWeight;exact prod_nonneg fun _ _ => by norm_num) ?_
  refine prod_nonneg fun i _ => ?_
  unfold arrowsAt
  split_ifs <;> norm_num

theorem eta_inc (U : Finset (Idx s)) (i : Idx s) (hi : i ∉ U) :
    eta (insert i U) ≤ 2 * eta U := by
  unfold eta
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [prod_insert hi,← mul_assoc,mul_comm (bitsMass v) _,mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by unfold bitsMass productChoiceWeight;exact prod_nonneg fun _ _ => by norm_num) ?_)
  · unfold arrowsAt; split_ifs <;> norm_num
  · refine prod_nonneg fun j _ => ?_
    unfold arrowsAt; split_ifs <;> norm_num

theorem eta_zero : eta (s:=s) ∅ = 1 := by
  simp [eta,bitsMass,productChoiceWeight,Spins,Idx]

def spun (a : (Idx s)) (v : (Spins s)) : (Spins s) := fun i => v (i+a)

theorem turn_eta (a : (Idx s)) (U : Finset (Idx s)) : eta (U.map (turn a)) = eta U := by
  let e : (Spins s) ≃ (Spins s) :=
    { toFun := spun a
      invFun := fun v i => v (i-a)
      left_inv := by intro v; funext i; simp [spun]
      right_inv := by intro v; funext i; simp [spun] }
  unfold eta
  conv_rhs => rw [← e.sum_comp]
  apply sum_congr rfl
  intro v _
  rw [prod_map]
  apply congrArg (bitsMass v * ·)
  apply prod_congr rfl
  intro i _
  change arrowsAt v (i+a) = arrowsAt (spun a v) i
  simp only [arrowsAt,spun]
  have h : i+a-1=i-1+a := by abel
  rw [h]
  rfl

theorem turn_sum (a : (Idx s)) (T : Finset (Idx s)) (f : Finset (Idx s) → ℝ) :
    (∑ R ∈ (T.map (turn a)).powerset, f R) =
      ∑ R ∈ T.powerset, f (R.map (turn a)) := by
  symm
  apply sum_bij (fun R _ => R.map (turn a))
  · intro R hr
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hr))
  · intro R _ U _ hu
    exact map_injective _ hu
  · intro R hR
    let g := (Equiv.addRight a).symm.toEmbedding
    refine ⟨R.map g, ?_, ?_⟩
    · apply mem_powerset.mpr
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      obtain ⟨k,hk,rfl⟩ := mem_map.mp (mem_powerset.mp hR hj)
      rw [show g (turn a k) = k from (Equiv.addRight a).symm_apply_apply k]
      exact hk
    · have he : g.trans (turn a) = Function.Embedding.refl (Idx s) := by
        apply Function.Embedding.ext
        intro i
        exact (Equiv.addRight a).apply_symm_apply i
      rw [map_map,he,map_refl]
  · intro R _
    rfl

end ResidualHall.Extension

noncomputable section
namespace ResidualHall.Extension
open PoissonReserve PoissonReserve.R019 Finset Polar
set_option maxHeartbeats 2500000
variable {s : ℕ} [NeZero s] {d u b : ℝ}

/-- Normalized joint rejection terms. u and b have already been divided by z. -/
def term (d u b : ℝ) (R U : Finset (Idx s)) :=
  u^(R.card-U.card) * b^U.card * eta U / bankDenominator d (R.card+U.card)
def rejects (d u b : ℝ) (R : Finset (Idx s)) :=
  ∑ U ∈ R.powerset, term d u b R U

omit [NeZero s] in
theorem denom (hd : 4*(s:ℝ)-1 ≤ d) {h : ℕ} (hh : h ≤ 2*s) :
    0 < bankDenominator d h := by
  refine prod_pos fun k hk => ?_
  have he : (k:ℝ)+1 ≤ 2*s := by exact_mod_cast (mem_range.mp hk).trans_le hh
  linarith

theorem nonneg (hd : 4*(s:ℝ)-1 ≤ d) (hu : 0 ≤ u) (hb : 0 ≤ b) (R : Finset (Idx s)) :
    0 ≤ rejects d u b R := by
  refine sum_nonneg fun U hU => div_nonneg (mul_nonneg (by positivity) (eta_pos _)) ?_
  have h : R.card ≤ s := by simpa [Idx] using card_le_univ R
  have := card_le_card (mem_powerset.mp hU)
  exact (denom hd (by omega : R.card + U.card ≤ 2*s)).le

theorem next_den (d : ℝ) (n : ℕ) :
    bankDenominator d (n+1) = bankDenominator d n * (d-2*n) := by
  simp [bankDenominator,prod_range_succ]

theorem decreases (hd : 4*(s:ℝ)-1 ≤ d) (hu : 0 ≤ u) (hb : 0 ≤ b) (cap : u+2*b ≤ 1)
    (R : Finset (Idx s)) (i : Idx s) (hi : i ∉ R) :
    2*((s:ℝ)-R.card)*rejects d u b (insert i R) ≤ rejects d u b R := by
  have size : R.card+1 ≤ s := by
    simpa [Idx,card_insert_of_notMem hi] using card_le_univ (insert i R)
  have sz : (R.card:ℝ)+1 ≤ s := by exact_mod_cast size
  unfold rejects
  rw [sum_powerset_insert hi,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro U hU
  have le := mem_powerset.mp hU
  have hi' : i ∉ U := fun h => hi (le h)
  have h := card_le_card le
  let n := R.card+U.card
  have nh : (n:ℝ) ≤ 2*R.card := by exact_mod_cast (show n ≤ 2*R.card by unfold n; omega)
  have den := denom hd (show n ≤ 2*s by unfold n; omega)
  have first : 2*((s:ℝ)-R.card) ≤ d-2*n := by linarith
  have second : 1 ≤ d-2*((n:ℝ)+1) := by linarith
  have fp : 0 < d-2*(n:ℝ) := by linarith
  have sp : 0 < d-2*((n:ℝ)+1) := by linarith
  let w := u^(R.card-U.card)*b^U.card
  have wp : 0 ≤ w := by unfold w; positivity
  have val : 0 ≤ w*eta U := mul_nonneg wp (eta_pos _)
  have e₁ : term d u b (insert i R) U =
      (w*eta U / bankDenominator d n) * u / (d-2*n) := by
    unfold term w
    rw [card_insert_of_notMem hi,show R.card+1-U.card = R.card-U.card+1 by omega,
      show R.card+1+U.card=n+1 by unfold n;omega,pow_succ,next_den,← div_div]
    ring
  have e₂ : term d u b (insert i R) (insert i U) =
      (w*eta (insert i U) / bankDenominator d n) * b / (d-2*n) / (d-2*((n:ℝ)+1)) := by
    unfold term w
    rw [card_insert_of_notMem hi,card_insert_of_notMem hi', Nat.add_sub_add_right,
      show R.card+1+(U.card+1)=n+1+1 by unfold n;omega,pow_succ b,
      next_den,next_den d n,Nat.cast_succ,← div_div,← div_div]
    ring
  rw [e₁,e₂]
  have ge : 0 ≤ w * eta (insert i U) := mul_nonneg wp (eta_pos _)
  have hv := div_nonneg val den.le
  have hh := div_nonneg (mul_nonneg (div_nonneg ge den.le) hb) fp.le
  have delta := div_le_self hh second
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (eta_inc U i hi') wp) den.le) hb) fp.le
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (delta.trans h1)) (by linarith : 0 ≤ 2*((s:ℝ)-R.card)))
  apply le_trans (mul_le_mul_of_nonneg_right first (add_nonneg
    (div_nonneg (mul_nonneg hv hu) fp.le) (hh.trans h1)))
  have e := mul_le_of_le_one_right hv cap
  refine le_trans (le_of_eq ?_) e
  field_simp

end ResidualHall.Extension


noncomputable section
namespace ResidualHall.Extension
open PoissonReserve PoissonReserve.R019 Finset Polar
set_option maxHeartbeats 1800000
variable {s : ℕ} [NeZero s]

theorem all_degrees (q : Finset (Idx s) → ℝ) (cy : Cyclic q)
    (S : Finset (Idx s) → ℝ) (z r : ℝ)
    (hz : 0 < z) (hr : 0 ≤ r) (rare : (s:ℝ)*r < 1)
    (pin : ∀ A, q A = z^A.card * S A)
    (one : S ∅ = 1)
    (loss : ∀ A i, S (insert i A) ≤ S A ∧ S A ≤ S (insert i A) + r)
    (x : Idx s → ℝ) (hx : ∀ i, 0 ≤ x i) (j : ℕ) (hj : j ≤ s) :
    arrayCoefficient q x j ≤ ((∑ i, x i)/s)^j * arrayCoefficient q (fun _ => 1) j := by
  match j with
  | 0 => simp [arrayCoefficient_zero]
  | 1 =>
    have e (i : Idx s) : q {i} = q {0} := by
      simpa [turn] using cy i {0}
    have hn : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
    simp only [arrayCoefficient_one,e,one_mul,sum_const,card_univ,nsmul_eq_mul,
      Idx,Fintype.card_fin,pow_one,← sum_mul]
    apply le_of_eq
    field_simp
  | j+2 => exact averaging q cy S z r hz hr rare pin one loss x hx j hj

/-- Joint inclusion law after summing the bank and local choices, as in (10). -/
def privateLaw (d z u b : ℝ) (T : Finset (Idx s)) :=
  ∑ R ∈ T.powerset, (-1:ℝ)^R.card *
    ∑ U ∈ R.powerset, z^(T.card-R.card)*u^(R.card-U.card)*b^U.card*eta U /
      bankDenominator d (R.card+U.card)

theorem spin_law (d z u b : ℝ) : Cyclic (s:=s) (privateLaw d z u b) := by
  intro a T
  unfold privateLaw
  simp only [turn_sum,card_map,turn_eta]

theorem normalize (d z u b : ℝ) (hz : 0 < z) (T : Finset (Idx s)) :
    privateLaw d z u b T = z^T.card * sieve (rejects d (u/z) (b/z)) ∅ T := by
  unfold privateLaw sieve
  rw [mul_sum]
  apply sum_congr rfl
  intro R hR
  rw [empty_union,mul_left_comm]
  apply congrArg (_ * ·)
  unfold rejects
  rw [mul_sum]
  apply sum_congr rfl
  intro U hU
  have a := card_le_card (mem_powerset.mp hR)
  have c := card_le_card (mem_powerset.mp hU)
  unfold term
  rw [div_pow,div_pow]
  conv_rhs =>
    lhs
    rw [show T.card = T.card-R.card+(R.card-U.card)+U.card by omega,pow_add,pow_add]
  field_simp

def alpha (d : ℝ) : ℝ := 1/3 + 1/(6*d*(1-1/d-3/(8*d*(d-2))))
def rate (d : ℝ) := (1+alpha d)/6

theorem clock_range {d : ℝ} (hd : 11 ≤ d) : 0 ≤ alpha d ∧ alpha d ≤ 1 := by
  have hd' : 0 < d := by linarith
  have e : 0 < 8*d*(d-2) := by
    have : 0 < d-2 := by linarith
    positivity
  have a : 1/d ≤ 1/4 := by rw [div_le_iff₀ hd'];linarith
  have b : 3/(8*d*(d-2)) ≤ 1/4 := by rw [div_le_iff₀ e];nlinarith
  have c : 3 ≤ 6*d*(1-1/d-3/(8*d*(d-2))) := by
    nlinarith only [hd,mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-1/d-3/(8*d*(d-2)) by linarith) hd'.le]
  have t : 0 < 6*d*(1-1/d-3/(8*d*(d-2))) := by linarith
  unfold alpha
  constructor
  · positivity
  · rw [← le_sub_iff_add_le',div_le_iff₀ t];linarith

theorem rescue_cycle (hs : 3 ≤ s) (d : ℝ) (hd : 4*(s:ℝ)-1 ≤ d) :
    let q := privateLaw (s:=s) d (rate d) (rate d-1/8) (alpha d/16)
    (∀ j, j+2 ≤ s → Live q (j+2) ∧ Good q j) ∧
    ∀ (x : Idx s → ℝ), (∀ i, 0 ≤ x i) → ∀ j, j ≤ s →
      arrayCoefficient q x j ≤ ((∑ i, x i)/s)^j * arrayCoefficient q (fun _ => 1) j := by
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨al,au⟩ := clock_range (show 11 ≤ d by linarith)
  have hz : 0 < rate d := by unfold rate; linarith
  let u := (rate d-1/8)/rate d
  let b := (alpha d/16)/rate d
  have hu : 0 ≤ u := div_nonneg (by unfold rate; linarith) hz.le
  have hb : 0 ≤ b := by unfold b; positivity
  have cap : u+2*b ≤ 1 := by
    unfold u b
    rw [← mul_div_assoc,← add_div,div_le_iff₀ hz];linarith
  let g := rejects (s:=s) d u b
  have pos : ∀ R, 0 ≤ g R := nonneg hd hu hb
  have dec (R : Finset (Idx s)) (i : Idx s) (hi : i ∉ R) :
      ((s:ℝ)-R.card)*g (insert i R) ≤ g R := by
    have d' : 2*((s:ℝ)-R.card)*g (insert i R) ≤ g R := decreases hd hu hb cap R i hi
    linarith [pos R]
  have one : g ∅ = 1 := by simp [g,rejects,term,eta_zero,bankDenominator]
  let S := sieve g ∅
  have unit : S ∅ = 1 := by simp [S,sieve,one]
  have sp : 0 < (s:ℝ) := by linarith
  have rare : (s:ℝ)*(1/(2*s)) < 1 := by field_simp;linarith
  have drop (A : Finset (Idx s)) (i : Idx s) : S (insert i A) ≤ S A ∧ S A ≤ S (insert i A)+1/(2*s) := by
    by_cases hi : i ∈ A
    · rw [insert_eq_of_mem hi];exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
    have hd' : Disjoint ({i} : Finset (Idx s)) A := by simp [hi]
    obtain ⟨a,c,_⟩ := sieve_bounds g pos dec A {i} hd'
    have t : g {i} ≤ 1/(2*s) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*s),mul_comm,← one]
      simpa only [card_empty,Nat.cast_zero,sub_zero,insert_empty_eq,g] using
        decreases hd hu hb cap (∅ : Finset (Idx s)) i (notMem_empty _)
    unfold S
    rw [step _ _ _ _ hi,insert_empty_eq]
    exact ⟨by linarith,by linarith⟩
  constructor
  · intro j hj
    exact signature _ S _ _ hz (by positivity) (by simpa [Idx] using rare)
      (normalize _ _ _ _ hz) unit drop j (by simpa [Idx] using hj)
  · exact all_degrees _ (spin_law _ _ _ _) S _ _ hz (by positivity) rare
      (normalize _ _ _ _ hz) unit drop

end ResidualHall.Extension
