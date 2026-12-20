module

public import PoissonReserve.CoefficientArrays
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Order.Compact

/-!
# P3: the variational contraction principle

For a strictly positive array `q` and a fixed degree `j`, a potential `D` on pinned sets bounds
the normalized coefficients as soon as, at every point of the simplex, some active child pays
for the step (`ContractionStep`). Uniform capacities (R031) and state-dependent credits
(R033, R038, R039) are special cases.

At a maximizer `x`, for an active `e`, the direction `x - δ_e/p_e` is feasible on both sides, so
its derivative vanishes; this identifies the maximum with the child coefficient at `e`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Conditional intensity off the pinned set. -/
def condLoad (q : Finset E → ℝ) (A : Finset E) (b : E → ℝ) : ℝ :=
  ∑ e ∈ Aᶜ, b e * (q (insert e A) / q A)

/-- Conditional pair ratio `q(A+e+f) q(A) / (q(A+e) q(A+f))`. -/
def condRatio (q : Finset E → ℝ) (A : Finset E) (e f : E) : ℝ :=
  q (insert e (insert f A)) * q A / (q (insert e A) * q (insert f A))

/-- Intensity of the child `e` at the normalized point `y`. -/
def childLoad (q : Finset E → ℝ) (A : Finset E) (y : E → ℝ) (e : E) : ℝ :=
  ∑ f ∈ (insert e A)ᶜ, y f * condRatio q A e f

/-- Some active child pays for the step from `A`, at every point of the simplex off `A`. -/
def ContractionStep (q : Finset E → ℝ) (j : ℕ) (D : Finset E → ℝ) : Prop :=
  ∀ (A : Finset E) (n : ℕ), 1 ≤ n → A.card + (n + 1) = j → ∀ y : E → ℝ, (∀ e, 0 ≤ y e) →
    (∑ e ∈ Aᶜ, y e) = 1 →
      ∃ e ∈ Aᶜ, 0 < y e ∧ D (insert e A) * childLoad q A y e ^ n ≤ D A

omit [Fintype E] in
theorem sum_ite_notMem [Fintype E] (A : Finset E) (g : E → ℝ) :
    (∑ e, if e ∈ A then 0 else g e) = ∑ e ∈ Aᶜ, g e := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => e ∈ A)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun e => e ∈ A)), zero_add]
  · refine Finset.sum_congr (by ext e; simp) fun e he => ?_
    simp only [Finset.mem_compl] at he
    simp [he]
  · intro e he
    simp [(Finset.mem_filter.1 he).2]

theorem arrayIterate_succ_compl (b : E → ℝ) (q : Finset E → ℝ) (k : ℕ) (A : Finset E) :
    arrayIterate b q (k + 1) A = ∑ e ∈ Aᶜ, b e * arrayIterate b q k (insert e A) :=
  sum_ite_notMem A fun e => b e * arrayIterate b q k (insert e A)

theorem arrayIterate_congr_off (q : Finset E → ℝ) (b c : E → ℝ) (k : ℕ) (A : Finset E)
    (h : ∀ e ∉ A, b e = c e) : arrayIterate b q k A = arrayIterate c q k A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    rw [arrayIterate_succ_compl, arrayIterate_succ_compl]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [h e (Finset.mem_compl.1 he), ih (insert e A)
      fun f hf => h f fun hfA => hf (Finset.mem_insert_of_mem hfA)]

theorem arrayIterate_smul (q : Finset E → ℝ) (b : E → ℝ) (c : ℝ) (k : ℕ) (A : Finset E) :
    arrayIterate (fun e => c * b e) q k A = c ^ k * arrayIterate b q k A := by
  induction k generalizing A with
  | zero => simp [arrayIterate]
  | succ k ih =>
    rw [arrayIterate_succ_compl, arrayIterate_succ_compl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih]; ring

theorem arrayIterate_nonneg' (q : Finset E → ℝ) (b : E → ℝ) (hq : ∀ A, 0 < q A)
    (hb : ∀ e, 0 ≤ b e) (k : ℕ) (A : Finset E) : 0 ≤ arrayIterate b q k A := by
  induction k generalizing A with
  | zero => exact (hq A).le
  | succ k ih =>
    rw [arrayIterate_succ_compl]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hb e) (ih _)

theorem arrayIterate_continuous (q : Finset E → ℝ) (k : ℕ) (A : Finset E) :
    Continuous fun b : E → ℝ => arrayIterate b q k A := by
  induction k generalizing A with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [arrayIterate_succ_compl]
    exact continuous_finsetSum _ fun e _ => (continuous_apply e).mul (ih _)

/-- Interchange of the two off-diagonal sums. -/
theorem sum_compl_insert_comm (A : Finset E) (g : E → E → ℝ) :
    (∑ e ∈ Aᶜ, ∑ f ∈ (insert e A)ᶜ, g e f) = ∑ f ∈ Aᶜ, ∑ e ∈ (insert f A)ᶜ, g e f := by
  refine Finset.sum_comm' fun e f => ?_
  simp only [Finset.mem_compl, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨fun h => h2 h.symm, h1⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, fun h => h1 h.symm, h3⟩

/-- Directional derivative of the iterated contraction. -/
theorem arrayIterate_hasDerivAt (q : Finset E → ℝ) (b v : E → ℝ) (k : ℕ) (A : Finset E) :
    HasDerivAt (fun t : ℝ => arrayIterate (fun e => b e + t * v e) q (k + 1) A)
      (((k : ℝ) + 1) * ∑ e ∈ Aᶜ, v e * arrayIterate b q k (insert e A)) 0 := by
  have lin : ∀ e, HasDerivAt (fun t : ℝ => b e + t * v e) (v e) 0 := fun e => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v e)).const_add (b e)
  induction k generalizing A with
  | zero =>
    have e0 : ∀ c : E → ℝ, arrayIterate c q (0 + 1) A = ∑ e ∈ Aᶜ, c e * q (insert e A) :=
      fun c => arrayIterate_succ_compl c q 0 A
    simp only [e0]
    have h := HasDerivAt.fun_sum (u := Aᶜ) fun e (_ : e ∈ Aᶜ) =>
      (lin e).mul_const (q (insert e A))
    simpa [arrayIterate] using h
  | succ k ih =>
    simp only [arrayIterate_succ_compl (k := k + 1)]
    have h := HasDerivAt.fun_sum (u := Aᶜ) fun e (_ : e ∈ Aᶜ) => (lin e).mul (ih (insert e A))
    refine h.congr_deriv ?_
    simp only [zero_mul, add_zero]
    rw [Finset.sum_add_distrib]
    have hs : (∑ e ∈ Aᶜ, b e * (((k : ℝ) + 1) *
        ∑ f ∈ (insert e A)ᶜ, v f * arrayIterate b q k (insert f (insert e A)))) =
        ((k : ℝ) + 1) * ∑ f ∈ Aᶜ, v f * arrayIterate b q (k + 1) (insert f A) := by
      simp only [arrayIterate_succ_compl, Finset.mul_sum]
      rw [sum_compl_insert_comm A]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.insert_comm f e A]; ring
    rw [hs]
    push_cast
    ring

theorem condLoad_smul (q : Finset E → ℝ) (A : Finset E) (b : E → ℝ) (c : ℝ) :
    condLoad q A (fun e => c * b e) = c * condLoad q A b := by
  simp only [condLoad, Finset.mul_sum, mul_assoc]

/-- The child intensity, in normalized coordinates. -/
theorem condLoad_child (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (A : Finset E) (x : E → ℝ) (e : E) :
    condLoad q (insert e A) x = childLoad q A (fun f => x f * (q (insert f A) / q A)) e := by
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 := (hq A).ne'
  have h2 := (hq (insert e A)).ne'
  have h3 := (hq (insert f A)).ne'
  rw [condRatio, Finset.insert_comm e f A]
  field_simp

/-- At a maximizer on the simplex the maximum equals the normalized child coefficient at
every active coordinate. -/
theorem maximizer_child (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (A : Finset E) (n : ℕ)
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (hA : ∀ e ∈ A, x e = 0) (hl : condLoad q A x = 1)
    (hmax : ∀ c : E → ℝ, (∀ e, 0 ≤ c e) → (∀ e ∈ A, c e = 0) → condLoad q A c = 1 →
      arrayIterate c q (n + 1) A ≤ arrayIterate x q (n + 1) A)
    (e : E) (he : e ∈ Aᶜ) (hpos : 0 < x e) :
    arrayIterate x q (n + 1) A * (q (insert e A) / q A) = arrayIterate x q n (insert e A) := by
  set p := q (insert e A) / q A with hp
  have hp0 : 0 < p := div_pos (hq _) (hq _)
  set v : E → ℝ := fun f => x f - if f = e then 1 / p else 0 with hv
  have hd := arrayIterate_hasDerivAt q x v n A
  have hloc : IsLocalMax
      (fun t : ℝ => arrayIterate (fun f => x f + t * v f) q (n + 1) A) 0 := by
    have hδ : 0 < min 1 (x e * p) := lt_min one_pos (mul_pos hpos hp0)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at ht
    have ht1 := abs_lt.1 ht.1
    have ht2 := abs_lt.1 ht.2
    have h0 : (fun f => x f + (0 : ℝ) * v f) = x := by funext f; ring
    rw [h0]
    apply hmax
    · intro f
      by_cases hfe : f = e
      · subst hfe
        simp only [hv, ite_true]
        have e1 : x f + t * (x f - 1 / p) = ((1 + t) * (x f * p) - t) / p := by
          field_simp
          ring
        rw [e1]
        refine div_nonneg ?_ hp0.le
        have hc : 0 < x f * p := mul_pos hpos hp0
        rcases le_total 0 t with h | h
        · nlinarith
        · nlinarith
      · simp only [hv, hfe, ite_false, sub_zero]
        have := hx f
        nlinarith
    · intro f hf
      have hfe : f ≠ e := fun h => Finset.mem_compl.1 he (h ▸ hf)
      simp [hv, hfe, hA f hf]
    · have e2 : condLoad q A (fun f => x f + t * v f) =
          condLoad q A x + t * (condLoad q A x - 1) := by
        have e3 : (∑ f ∈ Aᶜ, (if f = e then 1 / p else 0) * (q (insert f A) / q A)) = 1 := by
          rw [Finset.sum_eq_single e]
          · rw [← hp]; simp [hp0.ne']
          · intro f _ hf; simp [hf]
          · intro h; exact absurd he h
        rw [← e3]
        simp only [condLoad, hv, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [e2, hl]; ring
  have hz := hloc.hasDerivAt_eq_zero hd
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hz' := (mul_eq_zero.1 hz).resolve_left hn
  have e4 : (∑ f ∈ Aᶜ, v f * arrayIterate x q n (insert f A)) =
      arrayIterate x q (n + 1) A - 1 / p * arrayIterate x q n (insert e A) := by
    rw [arrayIterate_succ_compl]
    simp only [hv, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hf; simp [hf]
    · intro h; exact absurd he h
  rw [e4] at hz'
  have : arrayIterate x q (n + 1) A = 1 / p * arrayIterate x q n (insert e A) := by linarith
  rw [this]; field_simp

/-- **Contraction principle.** -/
theorem contraction_principle (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (j : ℕ) (D : Finset E → ℝ)
    (hbase : ∀ A : Finset E, A.card + 1 = j → 1 ≤ D A) (hstep : ContractionStep q j D)
    (m : ℕ) (A : Finset E) (hm : 1 ≤ m) (hA : A.card + m = j) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    arrayIterate b q m A ≤ D A * q A * condLoad q A b ^ m := by
  induction m, hm using Nat.le_induction generalizing A b with
  | base =>
    have e1 : arrayIterate b q 1 A = q A * condLoad q A b := by
      rw [arrayIterate_succ_compl, condLoad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have := (hq A).ne'
      simp only [arrayIterate]; field_simp
    have h0 : 0 ≤ q A * condLoad q A b := by rw [← e1]; exact arrayIterate_nonneg' q b hq hb 1 A
    rw [e1, pow_one, mul_assoc]
    exact le_mul_of_one_le_left h0 (hbase A hA)
  | succ n hn ih =>
    have hp : ∀ e, 0 < q (insert e A) / q A := fun e => div_pos (hq _) (hq _)
    -- normalized statement
    have key : ∀ c : E → ℝ, (∀ e, 0 ≤ c e) → (∀ e ∈ A, c e = 0) → condLoad q A c = 1 →
        arrayIterate c q (n + 1) A ≤ D A * q A := by
      intro c0 hc0 hcA hcl
      let K : Set (E → ℝ) := {c | (∀ e, 0 ≤ c e) ∧ (∀ e ∈ A, c e = 0) ∧ condLoad q A c = 1}
      have hcont : Continuous fun c : E → ℝ => condLoad q A c := by
        unfold condLoad
        exact continuous_finsetSum _ fun e _ => (continuous_apply e).mul continuous_const
      have hclosed : IsClosed K := by
        have h1 : IsClosed {c : E → ℝ | ∀ e, 0 ≤ c e} := by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
        have h2 : IsClosed {c : E → ℝ | ∀ e ∈ A, c e = 0} := by
          simp only [Set.ofPred_forall]
          exact isClosed_iInter fun e => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply e) continuous_const
        exact h1.inter (h2.inter (isClosed_eq hcont continuous_const))
      have hsub : K ⊆ Set.Icc (0 : E → ℝ) (fun e => 1 / (q (insert e A) / q A)) := by
        rintro c ⟨h1, h2, h3⟩
        refine ⟨h1, fun e => ?_⟩
        by_cases he : e ∈ A
        · rw [h2 e he]; exact (one_div_pos.2 (hp e)).le
        · rw [le_div_iff₀ (hp e), ← h3]
          exact Finset.single_le_sum (f := fun f => c f * (q (insert f A) / q A))
            (fun f _ => mul_nonneg (h1 f) (hp f).le) (Finset.mem_compl.2 he)
      have hcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hsub
      obtain ⟨x, hxK, hxmax⟩ := hcomp.exists_isMaxOn ⟨c0, hc0, hcA, hcl⟩
        (arrayIterate_continuous q (n + 1) A).continuousOn
      obtain ⟨hx, hxA, hxl⟩ := hxK
      have hxle : ∀ c : E → ℝ, (∀ e, 0 ≤ c e) → (∀ e ∈ A, c e = 0) → condLoad q A c = 1 →
          arrayIterate c q (n + 1) A ≤ arrayIterate x q (n + 1) A :=
        fun c h1 h2 h3 => hxmax (⟨h1, h2, h3⟩ : c ∈ K)
      refine (hxle c0 hc0 hcA hcl).trans ?_
      obtain ⟨e, he, hye, hstepe⟩ := hstep A n hn hA (fun f => x f * (q (insert f A) / q A))
        (fun f => mul_nonneg (hx f) (hp f).le) hxl
      have hxe : 0 < x e := pos_of_mul_pos_left hye (hp e).le
      have hid := maximizer_child q hq A n x hx hxA hxl hxle e he hxe
      have hcard : (insert e A).card + n = j := by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 he)]; omega
      have hch := ih (insert e A) hcard x hx
      rw [← hid, condLoad_child q hq] at hch
      have hqq : q (insert e A) = q A * (q (insert e A) / q A) := by
        have := (hq A).ne'; field_simp
      have h5 : arrayIterate x q (n + 1) A * (q (insert e A) / q A) ≤
          (D A * q A) * (q (insert e A) / q A) := by
        refine hch.trans ?_
        calc D (insert e A) * q (insert e A) *
              childLoad q A (fun f => x f * (q (insert f A) / q A)) e ^ n
            = (D (insert e A) * childLoad q A (fun f => x f * (q (insert f A) / q A)) e ^ n) *
                q (insert e A) := by ring
          _ ≤ D A * q (insert e A) := mul_le_mul_of_nonneg_right hstepe (hq _).le
          _ = _ := by rw [mul_assoc, ← hqq]
      exact le_of_mul_le_mul_right h5 (hp e)
    -- general activities
    set c : E → ℝ := fun e => if e ∈ A then 0 else b e with hc
    have hc0 : ∀ e, 0 ≤ c e := fun e => by simp only [hc]; split_ifs; exacts [le_rfl, hb e]
    have hcA : ∀ e ∈ A, c e = 0 := fun e he => by simp [hc, he]
    have hoff : ∀ e ∉ A, b e = c e := fun e he => by simp [hc, he]
    have hlc : condLoad q A b = condLoad q A c :=
      Finset.sum_congr rfl fun e he => by rw [hoff e (Finset.mem_compl.1 he)]
    rw [arrayIterate_congr_off q b c (n + 1) A hoff, hlc]
    have hl0 : 0 ≤ condLoad q A c := Finset.sum_nonneg fun e _ => mul_nonneg (hc0 e) (hp e).le
    rcases hl0.eq_or_lt with h0 | h0
    · have hz : ∀ e ∈ Aᶜ, c e = 0 := by
        intro e he
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun e _ => mul_nonneg (hc0 e) (hp e).le)).1 h0.symm e he
        exact (mul_eq_zero.1 h).resolve_right (hp e).ne'
      rw [arrayIterate_succ_compl, Finset.sum_eq_zero fun e he => by rw [hz e he, zero_mul], ← h0]
      simp
    · set L := condLoad q A c with hL
      have h := key (fun e => L⁻¹ * c e) (fun e => mul_nonneg (inv_pos.2 h0).le (hc0 e))
        (fun e he => by simp [hcA e he]) (by rw [condLoad_smul, ← hL, inv_mul_cancel₀ h0.ne'])
      rw [arrayIterate_smul, inv_pow, inv_mul_le_iff₀ (pow_pos h0 _)] at h
      linarith

/-- Root form: a bound for `j!` times the array coefficient. -/
theorem contraction_coefficient (q : Finset E → ℝ) (hq : ∀ A, 0 < q A) (hq0 : q ∅ = 1) (j : ℕ)
    (hj : 1 ≤ j) (D : Finset E → ℝ) (hbase : ∀ A : Finset E, A.card + 1 = j → 1 ≤ D A)
    (hstep : ContractionStep q j D) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (j.factorial : ℝ) * arrayCoefficient q b j ≤ (∑ e, b e * q {e}) ^ j * D ∅ := by
  have h := contraction_principle q hq j D hbase hstep j ∅ hj (by simp) b hb
  rw [arrayIterate_empty_factorial, hq0] at h
  simpa [condLoad, hq0, mul_comm] using h

omit [DecidableEq E] in
/-- Coefficients are monotone in the array: a majorant with the same singletons may be used. -/
theorem arrayCoefficient_mono (q q' : Finset E → ℝ) (h : ∀ A, q A ≤ q' A) (b : E → ℝ)
    (hb : ∀ e, 0 ≤ b e) (j : ℕ) : arrayCoefficient q b j ≤ arrayCoefficient q' b j := by
  unfold arrayCoefficient
  refine Finset.sum_le_sum fun B _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_right (h B) (Finset.prod_nonneg fun e _ => hb e)
  · exact le_rfl

end PoissonReserve.Paper1
