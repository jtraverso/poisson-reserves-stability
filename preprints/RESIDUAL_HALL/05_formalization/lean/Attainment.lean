import LowBounds
import ResidualHall.Law
import ResidualHall.Weighted
import ResidualHall.Endpoints

noncomputable section
namespace ResidualHall.Extension
open Finset PoissonReserve
set_option maxHeartbeats 1400000

def Valid {Ω : Type} [Fintype Ω] (n : ℕ) (μ : ℝ) (B : ℕ → ℝ)
    (p : Ω → ℝ) (X : Ω → ℕ) :=
  (∀ w, X w ≤ n) ∧ probabilityWeights p ∧ avg p X Nat.cast = μ ∧
  ∀ j, 2 ≤ j → j ≤ n → avg p X (ff j) ≤ B j

def excess (L x : ℕ) : ℝ := ↑(x-(L-1))

def Both (n L : ℕ) (μ : ℝ) (B : ℕ → ℝ) (u : ℝ) :=
  (∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (X : Ω → ℕ), Valid n μ B p X →
    avg p X (hit L) ≤ u ∧ avg p X (excess L) ≤ u) ∧
  ∃ (p : Option Bool → ℝ) (X : Option Bool → ℕ), Valid n μ B p X ∧
    avg p X (hit L) = u ∧ avg p X (excess L) = u

theorem ffzero {x j : ℕ} (h : x < j) : ff j x = 0 := by
  simp [ff,Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem ffpos {x j : ℕ} (h : j ≤ x) : 0 < ff j x := by
  unfold ff
  exact_mod_cast (Nat.descFactorial_pos.mpr h : 0 < x.descFactorial j)

theorem ffstep {x j : ℕ} (h : j ≤ x) :
    ff (j+1) x = ff j x * ((x:ℝ)-j) := by
  unfold ff
  rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub h,mul_comm]

theorem three_atoms {n L a i : ℕ} {μ x y v : ℝ} {B : ℕ → ℝ}
    (hl : L ≤ n) (ha : a+2 ≤ L) (hi : 2 ≤ i) (hi' : i ≤ L) (hc : L-1 ≤ 2*(i-1))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (ht : x+y+v = 1)
    (he : x*a + y*((a:ℝ)+1) + v*L = μ) (eq : B i = v*ff i L)
    (hn : ∀ j, L < j → j ≤ n → 0 ≤ B j)
    (mom : ∀ j, 2 ≤ j → j ≤ L → x*ff j a+y*ff j (a+1)+v*ff j L ≤ B j) :
    Both n L μ B v := by
  constructor
  · intro Ω inst p X valid
    have h := (valid.2.2.2 i hi (hi'.trans hl)).trans eq.le
    have hai : i-1+1 = i := by omega
    have hal : L-1+1 = L := by omega
    have h' : avg p X (ff (i-1+1)) ≤ v*ff (i-1+1) (L-1+1) := by rwa [hai,hal]
    unfold excess
    simpa only [hal] using sharp_pair (h:=L-1) (j:=i-1) valid.2.1.1 (by omega) hc h'
  let p : Option Bool → ℝ
    | none => x
    | some false => y
    | some true => v
  let X : Option Bool → ℕ
    | none => a
    | some false => a+1
    | some true => L
  have e (f : ℕ → ℝ) : avg p X f = x*f a + y*f (a+1) + v*f L := by
    simp [avg,Fintype.sum_option,p,X]
    ring
  refine ⟨p,X,⟨?_,⟨?_,?_⟩,?_,?_⟩,?_,?_⟩
  · rintro (_|(_|_)) <;> simp only [X] <;> omega
  · rintro (_|(_|_)) <;> simp [p,hx,hy,hv]
  · simp [Fintype.sum_option,p]; linarith
  · rw [e]; simpa using he
  · intro j hj hnj
    rw [e]
    by_cases h : j ≤ L
    · exact mom j hj h
    rw [ffzero (by omega : a < j),ffzero (by omega : a+1 < j),ffzero (by omega : L < j)]
    simpa using hn j (by omega) hnj
  · rw [e]; simp [hit,show ¬L ≤ a by omega,show ¬L ≤ a+1 by omega]
  · rw [e]; simp [excess,show a-(L-1)=0 by omega,show a+1-(L-1)=0 by omega,
      show L-(L-1)=1 by omega]

theorem weighted_attainment {n L : ℕ} {μ v : ℝ} {B : ℕ → ℝ} (h : Both n L μ B v) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (M : Ω → Finset (Fin n)),
      probabilityWeights p ∧ (∀ i, marginalMass p M i = μ/n) ∧
      (∀ j, 2 ≤ j → j ≤ n → ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
        (j.factorial:ℝ)*homogeneousMoment p M j w ≤ B j*((∑ i, w i)/n)^j) ∧
      avg p (fun x => (M x).card) (hit L) = v ∧ avg p (fun x => (M x).card) (excess L) = v := by
  obtain ⟨p,X,⟨hn,hp,he,hb⟩,ht,hc⟩ := h.2
  have hsize : ∀ i, X i ≤ Fintype.card (Fin n) := by simpa using hn
  refine ⟨Option Bool × Finset (Fin n),inferInstance,liftMass p X,Prod.snd,
    lift_probability p X hp hsize,?_,?_,?_,?_⟩
  · intro i
    rw [lift_marginal p X hp.1 hsize,he,Fintype.card_fin]
  · intro j hj hnj w hw
    simpa only [Fintype.card_fin] using uniform_lift p X hp.1 hsize j (B j) (hb j hj hnj) w hw
  · exact (lift_avg p X hsize (hit L)).trans ht
  · exact (lift_avg p X hsize (excess L)).trans hc

end ResidualHall.Extension

noncomputable section
namespace ResidualHall.Extension
open Finset PoissonReserve
set_option maxHeartbeats 2800000

variable {a n L : ℕ} {μ θ : ℝ} {B : ℕ → ℝ}

theorem on_grid (j a : ℕ) (w : ℝ) :
    line (ff j) a w = ((a:ℝ)+1-w)*ff j a + (w-a)*ff j (a+1) := by
  unfold line slope; ring

theorem lower_line (ha : (a:ℝ) ≤ μ) (ha' : μ < (a:ℝ)+1) (j b : ℕ) :
    line (ff j) b μ ≤ line (ff j) a μ := by
  have f (k : ℕ) : line (ff j) b k ≤ ff j k :=
    sub_nonneg.mp (gap_pos (ff_convex j) b k)
  rw [on_grid j a μ]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (f a) (by linarith : 0 ≤ (a:ℝ)+1-μ))
    (mul_le_mul_of_nonneg_left (f (a+1)) (by linarith : 0 ≤ μ-a)))
  unfold line
  push_cast
  apply le_of_eq
  ring

theorem gap_le_ff (j b L : ℕ) (hb : b ≤ L) : gap (ff j) b L ≤ ff j L := by
  apply sub_le_self
  have inc : ff j b ≤ ff j (b+1) := by
    unfold ff
    exact_mod_cast (increasing j (Nat.le_succ b) : b.descFactorial j ≤ (b+1).descFactorial j)
  exact add_nonneg (by unfold ff; positivity)
    (mul_nonneg (sub_nonneg.mpr inc) (sub_nonneg.mpr (by exact_mod_cast hb)))

theorem interpolated (ha : 10 ≤ a) (lo : (a:ℝ) ≤ μ) (hi : μ < (a:ℝ)+1)
    (ht0 : 0 ≤ θ) (ht : θ ≤ 1/2) (stepB : ∀ j, B (j+1) = B j * (μ-j*θ))
    (one : B 1 = μ) (pos : ∀ i, i ≤ a+2 → 0 ≤ B i)
    (i : ℕ) (hi' : i < a) :
    line (ff (i+2)) a μ ≤ P a i * B (i+2) := by
  have ap : (10:ℝ) ≤ a := by exact_mod_cast ha
  induction i with
  | zero =>
    have step2 (x : ℕ) (h : 1 ≤ x) : ff 2 x = (x:ℝ)*(x-1) := by
      rw [ffstep (j:=1) h]
      simp [ff]
    rw [pzero _ ha,on_grid,step2 a (by omega),step2 (a+1) (by omega)]
    push_cast
    have e : B 2 = μ*(μ-θ) := by simpa [one] using stepB 1
    have he : B 2 ≤ (a+1:ℝ)^2 := by
      rw [e]
      nlinarith [mul_nonneg (show 0 ≤ μ by linarith) ht0]
    have hv : (2*(a:ℝ)-1)/(4*(a+1)^2) * B 2 ≤ (2*(a:ℝ)-1)/4 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4)]
      nlinarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 2*(a:ℝ)-1)]
    nlinarith only [hv,e,lo,sq_nonneg (μ-a-1/2),
      mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ μ)]
  | succ i ih =>
    have il : (i:ℝ)+1 < a := by exact_mod_cast hi'
    have inon : 0 ≤ (i:ℝ) := by positivity
    have num : 0 ≤ (a:ℝ)-1-i := by linarith
    have den : 0 < (a:ℝ)-1-i/2 := by linarith
    have base : (a:ℝ)-1-i/2 ≤ μ-((i:ℝ)+2)*θ := by
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (i:ℝ)+2 by positivity)]
    have bound : line (ff (i+2+1)) a μ ≤ line (ff (i+2)) a μ * (a-1-i) := by
      rw [on_grid,on_grid,ffstep (x:=a) (by omega : i+2 ≤ a),
        ffstep (x:=a+1) (by omega : i+2 ≤ a+1)]
      push_cast
      have hn : 0 ≤ ff (i+2) a := by unfold ff; positivity
      nlinarith only [mul_nonneg (show 0 ≤ (a:ℝ)+1-μ by linarith) hn]
    rw [show i.succ+2 = i+2+1 by omega,psucc a i hi',stepB (i+2),Nat.cast_add,Nat.cast_ofNat]
    refine (bound.trans (mul_le_mul_of_nonneg_right (ih (by omega)) num)).trans ?_
    have he : P a i * B (i+2) * (a-1-i) =
        P a i * ((a-1-i)/(a-1-i/2)) * (B (i+2)*(a-1-i/2)) := by
      rw [show ∀ w : ℝ, P a i * ((a-1-i)/(a-1-i/2)) * (w*(a-1-i/2)) =
          P a i * w * (((a-1-i)/(a-1-i/2))*(a-1-i/2)) from fun w => by ring,
        div_mul_cancel₀ _ den.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left base (pos _ (by omega)))
      (mul_nonneg (pp _ _) (div_nonneg num den.le))

theorem upper_atom (ha : 10 ≤ a) (hi : μ < (a:ℝ)+1)
    (ht : 0 ≤ θ) (hl : 2*a+3 ≤ L)
    (stepB : ∀ j, B (j+1) = B j * (μ-j*θ)) (pos : ∀ i, i ≤ a+2 → 0 ≤ B i)
    {v : ℝ} (hv : v*ff (a+2) L ≤ B (a+2))
    (h j : ℕ) (hj : h+j = a+2) :
    v*ff j L ≤ T a h * B j := by
  induction h generalizing j with
  | zero =>
    rw [show j = a+2 by omega]
    simpa [T,tn,td] using hv
  | succ h ih =>
    have u := ih (j+1) (by omega)
    rw [ffstep (by omega : j ≤ L),← mul_assoc,stepB j] at u
    have he : (a:ℝ)+2+h ≤ (L:ℝ)-j := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show a+2+h+j ≤ L by omega)
    have hw : μ-j*θ ≤ a+1 := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) ht]
    have hp := pos j (by omega)
    have hh : 0 < (a:ℝ)+2+h := by positivity
    rw [tsucc]
    apply le_of_mul_le_mul_right _ (hh.trans_le he)
    refine u.trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw hp) (tp a h)) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left he
      (mul_nonneg (mul_nonneg (tp a h) (by positivity)) hp))
    apply le_of_eq
    field_simp

/-- Uniform sharpness for arbitrary factorial caps of the form (8).
The integer a is characterized by its two floor inequalities. -/
theorem high (ha : 10 ≤ a) (lo : (a:ℝ) ≤ μ) (hi : μ < (a:ℝ)+1)
    (ht0 : 0 ≤ θ) (ht : θ ≤ 1/2) (hl : 2*a+3 ≤ L) (hln : L ≤ n)
    (stepB : ∀ j, B (j+1) = B j * (μ-j*θ)) (one : B 1 = μ)
    (pos : ∀ i, i ≤ n → 0 < B i) :
    ∃ i, 1 ≤ i ∧ i ≤ L ∧ L+1 ≤ 2*i ∧
      (∀ j, 1 ≤ j → j ≤ L → B i / ff i L ≤ B j / ff j L) ∧
      Both n L μ B (B i / ff i L) := by
  have ap : (10:ℝ) ≤ a := by exact_mod_cast ha
  have big : 2*(a:ℝ)+3 ≤ L := by exact_mod_cast hl
  let R := fun j => B j / ff j L
  obtain ⟨i,him,himn⟩ := exists_min_image (Icc 1 L) R ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨hi1,hiL⟩ := mem_Icc.mp him
  let v := R i
  have minR (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ L) : v ≤ B j / ff j L :=
    himn j (mem_Icc.mpr ⟨hj,hj'⟩)
  have cap (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ L) : v * ff j L ≤ B j :=
    (le_div_iff₀ (ffpos hj')).mp (minR j hj hj')
  have eq : B i = v*ff i L := (div_mul_cancel₀ _ (ffpos hiL).ne').symm
  have hp : 0 < v := div_pos (pos i (by omega)) (ffpos hiL)
  have cut : L+1 ≤ 2*i := by
    by_contra h
    have hL : (a:ℝ)+2+i ≤ L := by exact_mod_cast (show a+2+i ≤ L by omega)
    have hm : μ-i*θ < L-(i:ℝ) := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) ht0]
    have e := cap (i+1) (by omega) (by omega)
    rw [ffstep hiL,stepB i,← mul_assoc,← eq] at e
    exact not_lt.mpr e (mul_lt_mul_of_pos_left hm (pos i (by omega)))
  refine ⟨i,hi1,hiL,cut,minR,?_⟩
  have hu : (L:ℝ)*v ≤ μ := by
    have h := cap 1 le_rfl (by omega)
    simpa [ff,one,mul_comm] using h
  have hv : v < 1 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) L)]
  obtain ⟨b,x,y,hb,hx,hy,hw,he,hf⟩ := primal (by omega : 2 ≤ L) hv (by linarith : μ ≤ L-1)
    hp.le hu
  refine three_atoms hln hb (by omega) hiL (by omega) hx hy hp.le hw he eq
    (fun j _ h => (pos j h).le) ?_
  intro j hj hj'
  rw [hf]
  have e := add_le_add (lower_line lo hi j b)
    (mul_le_mul_of_nonneg_right (gap_le_ff j b L (by omega)) hp.le)
  rw [mul_comm (ff j L)] at e
  refine e.trans ?_
  by_cases hs : j ≤ a+1
  · obtain ⟨k,hk⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    have pn' : ∀ l, l ≤ a+2 → 0 ≤ B l := fun l _ => (pos l (by omega)).le
    have pa := interpolated ha lo hi ht0 ht stepB one pn' k (by omega)
    have ta := upper_atom ha hi ht0 hl stepB pn' (cap (a+2) (by omega) (by omega))
      (a-k) (k+2) (by omega)
    rw [hk]
    exact (add_le_add pa ta).trans (by
      rw [← add_mul]
      exact mul_le_of_le_one_left (pn' _ (by omega)) (combine ha (by omega)))
  rw [on_grid,ffzero (by omega : a < j),ffzero (by omega : a+1 < j)]
  simpa using cap j (by omega) hj'

def bound (n : ℕ) (μ c : ℝ) (j : ℕ) : ℝ := μ^j * degreeProfile (c/n) j

theorem threshold (ha : 10 ≤ a) (lo : (a:ℝ) ≤ μ) (hi : μ < (a:ℝ)+1)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hl : 2*a+3 ≤ L) (hln : L ≤ n) :
    let B := bound n μ c
    ∃ i, 1 ≤ i ∧ i ≤ L ∧ L+1 ≤ 2*i ∧
      (∀ j, 1 ≤ j → j ≤ L → B i / ff i L ≤ B j / ff j L) ∧
      Both n L μ B (B i / ff i L) := by
  have ap : (10:ℝ) ≤ a := by exact_mod_cast ha
  have big : 2*(a:ℝ)+3 ≤ n := by exact_mod_cast hl.trans hln
  have hn : (0:ℝ) < n := by linarith
  have hm : 0 < μ := by linarith
  have ht : μ*c/n ≤ (1:ℝ)/2 := by
    rw [div_le_iff₀ hn]
    linarith [mul_le_of_le_one_right hm.le hc']
  refine high (B:=bound n μ c) ha lo hi (by positivity) ht hl hln ?_ ?_ ?_
  · intro j
    unfold bound
    rw [pow_succ,degreeProfile_succ]
    ring
  · simp [bound,degreeProfile_one]
  · intro i hi'
    unfold bound degreeProfile
    refine mul_pos (pow_pos hm _) (prod_pos fun j hj => sub_pos.mpr ?_)
    have lt : (j:ℝ) < n := by exact_mod_cast (mem_range.mp hj).trans_le hi'
    rw [← mul_div_assoc,div_lt_one hn]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg j) hc').trans_lt lt

end ResidualHall.Extension
