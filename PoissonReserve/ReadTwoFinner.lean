module

public import PoissonReserve.ReadTwoCauchy
public import Mathlib.Algebra.BigOperators.Fin


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019.ReadTwo

variable {Ω E : Type*} [Fintype Ω]

/-- Expectation with respect to independent finite coordinates. -/
def productMean {n : ℕ} (μ : Fin n → Ω → ℝ) (f : (Fin n → Ω) → ℝ) : ℝ :=
  ∑ x, (∏ i, μ i (x i)) * f x

def productL2 {n : ℕ} (μ : Fin n → Ω → ℝ) (f : (Fin n → Ω) → ℝ) : ℝ :=
  Real.sqrt (productMean μ (fun x => f x ^ 2))

/-- A factor reads only coordinates in the displayed finite set. -/
def DependsOn {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Ω) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem productMean_nonneg {n : ℕ} (μ : Fin n → Ω → ℝ)
    (f : (Fin n → Ω) → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ productMean μ f := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => hμ i (x i))) (hf x)

theorem productMean_mono {n : ℕ} (μ : Fin n → Ω → ℝ)
    (f g : (Fin n → Ω) → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hfg : ∀ x, f x ≤ g x) : productMean μ f ≤ productMean μ g := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (hfg x)
    (Finset.prod_nonneg (fun i _ => hμ i (x i)))

theorem productMean_zero (μ : Fin 0 → Ω → ℝ) (f : (Fin 0 → Ω) → ℝ) :
    productMean μ f = f Fin.elim0 := by
  simp only [productMean, Fin.prod_univ_zero, one_mul, Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

/-- Finite Fubini, eliminating the first coordinate last. -/
theorem productMean_succ {n : ℕ} (μ : Fin (n + 1) → Ω → ℝ)
    (f : (Fin (n + 1) → Ω) → ℝ) :
    productMean μ f = productMean (fun i => μ i.succ)
      (fun y => weightedMean (μ 0) (fun a => f (Fin.cons a y))) := by
  unfold productMean weightedMean
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Ω)).sum_comp
    (fun x => (∏ i, μ i (x i)) * f x)]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (∏ i, μ i ((Fin.cons a y : Fin (n + 1) → Ω) i)) * f (Fin.cons a y) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

theorem productL2_zero (μ : Fin 0 → Ω → ℝ) (f : (Fin 0 → Ω) → ℝ)
    (hf : ∀ x, 0 ≤ f x) : productL2 μ f = f Fin.elim0 := by
  unfold productL2
  rw [productMean_zero, Real.sqrt_sq (hf _)]

theorem productL2_sq {n : ℕ} (μ : Fin n → Ω → ℝ) (f : (Fin n → Ω) → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) :
    productL2 μ f ^ 2 = productMean μ (fun x => f x ^ 2) :=
  Real.sq_sqrt (productMean_nonneg μ _ hμ (fun _ => sq_nonneg _))

theorem productL2_succ {n : ℕ} (μ : Fin (n + 1) → Ω → ℝ)
    (f : (Fin (n + 1) → Ω) → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) :
    productL2 (fun i => μ i.succ)
      (fun y => l2Mean (μ 0) (fun a => f (Fin.cons a y))) = productL2 μ f := by
  unfold productL2
  rw [productMean_succ μ]
  congr 1
  apply congrArg (productMean (fun i => μ i.succ))
  funext y
  exact Real.sq_sqrt (weightedMean_nonneg (μ 0) _ (hμ 0) (fun _ => sq_nonneg _))

def tailDependencies {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.succ ∈ S)

theorem dependsOn_l2_tail {n : ℕ} (S : Finset (Fin (n + 1)))
    (f : (Fin (n + 1) → Ω) → ℝ) (hdep : DependsOn S f) (μ : Ω → ℝ) :
    DependsOn (tailDependencies S) (fun y => l2Mean μ (fun a => f (Fin.cons a y))) := by
  intro y z hyz
  have hfun : (fun a => f (Fin.cons a y)) = (fun a => f (Fin.cons a z)) := by
    funext a
    apply hdep
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      rfl
    · intro j hj
      exact hyz j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  exact congrArg (l2Mean μ) hfun

omit [Fintype Ω] in
theorem dependsOn_first_constant {n : ℕ} (S : Finset (Fin (n + 1)))
    (f : (Fin (n + 1) → Ω) → ℝ) (hdep : DependsOn S f) (hzero : 0 ∉ S)
    (y : Fin n → Ω) (a a₀ : Ω) : f (Fin.cons a y) = f (Fin.cons a₀ y) := by
  apply hdep
  intro i
  refine Fin.cases ?_ ?_ i
  · intro hi
    exact (hzero hi).elim
  · intro _ _
    rfl

variable [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem tailDependencies_read_two {n : ℕ} (D : E → Finset (Fin (n + 1)))
    (hread : ∀ i, (Finset.univ.filter (fun e => i ∈ D e)).card ≤ 2) :
    ∀ i, (Finset.univ.filter (fun e => i ∈ tailDependencies (D e))).card ≤ 2 := by
  intro i
  simpa [tailDependencies] using hread i.succ

/-- Finner's read-two inequality for arbitrary independent finite coordinates.
Each nonnegative factor may read many coordinates; each coordinate is read by at most two factors. -/
theorem read_two_finner [Nonempty Ω] {n : ℕ}
    (μ : Fin n → Ω → ℝ) (f : E → (Fin n → Ω) → ℝ)
    (D : E → Finset (Fin n))
    (hμ : ∀ i a, 0 ≤ μ i a) (hnorm : ∀ i, ∑ a, μ i a = 1)
    (hf : ∀ e x, 0 ≤ f e x) (hdep : ∀ e, DependsOn (D e) (f e))
    (hread : ∀ i, (Finset.univ.filter (fun e => i ∈ D e)).card ≤ 2) :
    productMean μ (fun x => ∏ e, f e x) ≤ ∏ e, productL2 μ (f e) := by
  induction n with
  | zero =>
      rw [productMean_zero]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro e _
      exact (productL2_zero μ (f e) (hf e)).symm
  | succ n ih =>
      let g : E → (Fin n → Ω) → ℝ :=
        fun e y => l2Mean (μ 0) (fun a => f e (Fin.cons a y))
      let D' : E → Finset (Fin n) := fun e => tailDependencies (D e)
      have hg : ∀ e y, 0 ≤ g e y := fun _ _ => Real.sqrt_nonneg _
      have hdep' : ∀ e, DependsOn (D' e) (g e) :=
        fun e => dependsOn_l2_tail (D e) (f e) (hdep e) (μ 0)
      have hread' : ∀ i, (Finset.univ.filter (fun e => i ∈ D' e)).card ≤ 2 :=
        tailDependencies_read_two D hread
      have hlocal : ∀ y,
          weightedMean (μ 0) (fun a => ∏ e, f e (Fin.cons a y)) ≤ ∏ e, g e y := by
        intro y
        apply one_variable_read_two (μ 0) (fun e a => f e (Fin.cons a y))
          (hμ 0) (hnorm 0) (fun e a => hf e (Fin.cons a y)) (Classical.choice ‹Nonempty Ω›)
          (Finset.univ.filter (fun e => 0 ∈ D e)) (hread 0)
        intro e he a
        apply dependsOn_first_constant (D e) (f e) (hdep e)
        simpa using he
      calc
        productMean μ (fun x => ∏ e, f e x) =
            productMean (fun i => μ i.succ)
              (fun y => weightedMean (μ 0) (fun a => ∏ e, f e (Fin.cons a y))) :=
          productMean_succ μ _
        _ ≤ productMean (fun i => μ i.succ) (fun y => ∏ e, g e y) :=
          productMean_mono _ _ _ (fun i => hμ i.succ) hlocal
        _ ≤ ∏ e, productL2 (fun i => μ i.succ) (g e) :=
          ih _ _ D' (fun i => hμ i.succ) (fun i => hnorm i.succ) hg hdep' hread'
        _ = ∏ e, productL2 μ (f e) := by
          apply Finset.prod_congr rfl
          intro e _
          exact productL2_succ μ (f e) hμ

/-- Equivalent square form, with no square roots in the conclusion. -/
theorem read_two_finner_squared [Nonempty Ω] {n : ℕ}
    (μ : Fin n → Ω → ℝ) (f : E → (Fin n → Ω) → ℝ)
    (D : E → Finset (Fin n))
    (hμ : ∀ i a, 0 ≤ μ i a) (hnorm : ∀ i, ∑ a, μ i a = 1)
    (hf : ∀ e x, 0 ≤ f e x) (hdep : ∀ e, DependsOn (D e) (f e))
    (hread : ∀ i, (Finset.univ.filter (fun e => i ∈ D e)).card ≤ 2) :
    productMean μ (fun x => ∏ e, f e x) ^ 2 ≤
      ∏ e, productMean μ (fun x => f e x ^ 2) := by
  have h := read_two_finner μ f D hμ hnorm hf hdep hread
  have hleft := productMean_nonneg μ (fun x => ∏ e, f e x) hμ
    (fun x => Finset.prod_nonneg (fun e _ => hf e x))
  calc
    _ ≤ (∏ e, productL2 μ (f e)) ^ 2 := by nlinarith
    _ = ∏ e, productL2 μ (f e) ^ 2 := (Finset.prod_pow _ _ _).symm
    _ = _ := by simp_rw [productL2_sq μ _ hμ]

/-- A convenient moment-bound form of the finite read-two inequality. -/
theorem read_two_finner_of_second_moment [Nonempty Ω] {n : ℕ}
    (μ : Fin n → Ω → ℝ) (f : E → (Fin n → Ω) → ℝ)
    (D : E → Finset (Fin n)) (M : E → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hnorm : ∀ i, ∑ a, μ i a = 1)
    (hf : ∀ e x, 0 ≤ f e x) (hdep : ∀ e, DependsOn (D e) (f e))
    (hread : ∀ i, (Finset.univ.filter (fun e => i ∈ D e)).card ≤ 2)
    (hM : ∀ e, 0 ≤ M e)
    (hsecond : ∀ e, productMean μ (fun x => f e x ^ 2) ≤ M e ^ 2) :
    productMean μ (fun x => ∏ e, f e x) ≤ ∏ e, M e := by
  apply (read_two_finner μ f D hμ hnorm hf hdep hread).trans
  apply Finset.prod_le_prod₀
  · intro e _
    exact Real.sqrt_nonneg _
  · intro e _
    have hs := productL2_sq μ (f e) hμ
    have hp : 0 ≤ productL2 μ (f e) := Real.sqrt_nonneg _
    nlinarith [hsecond e, hM e]

end PoissonReserve.R019.ReadTwo
