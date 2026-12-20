module

public import PoissonReserve.ReadTwoFinner
public import Mathlib.Data.Fintype.EquivFin


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019.ReadTwo

variable {I J Ω E : Type*}

def assignmentEquiv (e : I ≃ J) : (I → Ω) ≃ (J → Ω) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp

def independentMean [Fintype I] [DecidableEq I] [Fintype Ω]
    (μ : I → Ω → ℝ) (f : (I → Ω) → ℝ) : ℝ :=
  ∑ x, (∏ i, μ i (x i)) * f x

def Reads (S : Finset I) (f : (I → Ω) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem independentMean_reindex [Fintype I] [Fintype J] [Fintype Ω] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (μ : J → Ω → ℝ) (f : (J → Ω) → ℝ) :
    independentMean (fun i => μ (e i)) (fun x => f (assignmentEquiv e x)) = independentMean μ f := by
  classical
  have hprod : ∀ x : I → Ω, (∏ i, μ (e i) (x i)) =
      ∏ j, μ j ((assignmentEquiv e x) j) := by
    intro x
    simpa only [assignmentEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply] using
      e.prod_comp (fun j => μ j (x (e.symm j)))
  unfold independentMean
  simp_rw [hprod]
  exact (@assignmentEquiv I J Ω e).sum_comp (fun x => (∏ j, μ j (x j)) * f x)

theorem independentMean_nonneg [Fintype I] [Fintype Ω] [DecidableEq I]
    (μ : I → Ω → ℝ) (f : (I → Ω) → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hf : ∀ x, 0 ≤ f x) : 0 ≤ independentMean μ f := by
  classical
  exact Finset.sum_nonneg (fun x _ =>
    mul_nonneg (Finset.prod_nonneg (fun i _ => hμ i (x i))) (hf x))

/-- The finite read-two theorem with an arbitrary finite coordinate type. -/
theorem read_two_finner_arbitrary [Fintype I] [Fintype E] [Fintype Ω] [Nonempty Ω]
    [DecidableEq I] [DecidableEq E]
    (μ : I → Ω → ℝ) (f : E → (I → Ω) → ℝ) (D : E → Finset I)
    (hμ : ∀ i a, 0 ≤ μ i a) (hnorm : ∀ i, ∑ a, μ i a = 1)
    (hf : ∀ e x, 0 ≤ f e x) (hdep : ∀ e, Reads (D e) (f e))
    (hread : ∀ i, (Finset.univ.filter (fun e => i ∈ D e)).card ≤ 2) :
    independentMean μ (fun x => ∏ e, f e x) ≤
      ∏ e, Real.sqrt (independentMean μ (fun x => f e x ^ 2)) := by
  classical
  let c : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let D' : E → Finset (Fin (Fintype.card I)) :=
    fun e => Finset.univ.filter (fun i => c i ∈ D e)
  let f' : E → (Fin (Fintype.card I) → Ω) → ℝ :=
    fun e x => f e (assignmentEquiv c x)
  have hdep' : ∀ e, DependsOn (D' e) (f' e) := by
    intro e x y hxy
    apply hdep e
    intro i hi
    exact hxy (c.symm i) (by simpa [D'] using hi)
  have hread' : ∀ i, (Finset.univ.filter (fun e => i ∈ D' e)).card ≤ 2 := by
    intro i
    simpa only [D', Finset.mem_filter, Finset.mem_univ, true_and] using hread (c i)
  have h := read_two_finner (fun i => μ (c i)) f' D'
    (fun i => hμ (c i)) (fun i => hnorm (c i))
    (fun e x => hf e (assignmentEquiv c x)) hdep' hread'
  have hmean : productMean (fun i => μ (c i)) (fun x => ∏ e, f' e x) =
      independentMean μ (fun x => ∏ e, f e x) := by
    simpa only [productMean, independentMean, f'] using
      independentMean_reindex c μ (fun x => ∏ e, f e x)
  have hnormeq : ∀ e, productL2 (fun i => μ (c i)) (f' e) =
      Real.sqrt (independentMean μ (fun x => f e x ^ 2)) := by
    intro e
    unfold productL2
    congr 1
    simpa only [productMean, independentMean, f'] using
      independentMean_reindex c μ (fun x => f e x ^ 2)
  rw [hmean] at h
  simpa only [hnormeq] using h

end PoissonReserve.R019.ReadTwo
