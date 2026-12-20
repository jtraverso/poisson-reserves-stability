module

public import PoissonReserve.ConditionalRowBudget
public import PoissonReserve.ArrayCurvatureAdapter
public import PoissonReserve.OptimizedCurvature


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem sum_unpinned_erase (A : Finset E) (e : Unpinned A) (F : E → ℝ) :
    (∑ f ∈ Finset.univ.erase e, F f.val) =
      ∑ f ∈ (unpinnedEdges A).erase e.val, F f := by
  apply Finset.sum_bij (fun f _ => f.val)
  · intro f hf
    apply Finset.mem_erase.mpr
    constructor
    · intro h
      exact (Finset.mem_erase.mp hf).1 (Subtype.ext h)
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, f.property⟩
  · intro f _ g _ h
    exact Subtype.ext h
  · intro f hf
    let f' : Unpinned A := ⟨f, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hf).2).2⟩
    refine ⟨f', ?_, rfl⟩
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    exact (Finset.mem_erase.mp hf).1 (congrArg Subtype.val h)
  · intro f _
    rfl

omit [Fintype B] [DecidableEq B] in
theorem card_unpinned_subtype (A : Finset E) :
    Fintype.card (Unpinned A) = Fintype.card E - A.card := by
  change Fintype.card {e : E // e ∉ A} = _
  rw [Fintype.card_subtype_compl (fun e => e ∈ A)]
  simp

theorem redirection_rawHessian_of_local (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (D θ : ℝ)
    (hbound : LocalIncidenceBudgetBound h θ) (hθ : 0 ≤ θ)
    (hD : (Fintype.card E : ℝ)+2 ≤ D)
    (hrank : (Fintype.card E : ℝ) ≤ D*(1-θ)) (A : Finset E) :
    HasNoPositivePlane (rawConditionalHessian (redirectionInclusion net h) D A) := by
  have ha := Finset.card_le_univ A
  have ha' : (A.card : ℝ) ≤ Fintype.card E := by exact_mod_cast ha
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  apply rawConditionalHessian_of_budget (redirectionInclusion net h) D θ A
    (fun e => edgeWeight net A e.val)
  · exact redirectionInclusion_positive net h h0 A
  · intro e
    exact redirectionInclusion_positive net h h0 _
  · intro e
    exact (edgeWeight_bounds net A e.val).1
  · intro e
    change (∑ f ∈ Finset.univ.erase e,
      |globalConditionalRatio net h A e.val f.val - 1| *
        (edgeWeight net A f.val / edgeWeight net A e.val)) ≤ θ
    rw [sum_unpinned_erase A e (fun f => |globalConditionalRatio net h A e.val f - 1| *
      (edgeWeight net A f / edgeWeight net A e.val))]
    exact redirection_conditional_row_budget_of_local net h h0 h1 θ hbound A e.val e.property
  · linarith
  · rw [card_unpinned_subtype, Nat.cast_sub ha]
    nlinarith [mul_nonneg hA0 hθ]

/-- An all-degree bound for the actual finite law, parametrized by any certified
local budget and compatible homogenizing degree. -/
theorem redirection_profile_of_local (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (D θ : ℝ)
    (hbound : LocalIncidenceBudgetBound h θ) (hθ : 0 ≤ θ)
    (hD : (Fintype.card E : ℝ)+2 ≤ D)
    (hrank : (Fintype.card E : ℝ) ≤ D*(1-θ))
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (j : ℕ) (hj : j ≤ Fintype.card E) :
    arrayCoefficient (redirectionInclusion net h) b j ≤
      ((((3+h)/18)*(∑ e, b e))^j/(Nat.factorial j : ℝ))*degreeProfile (1/D) j := by
  have hc := array_curvature_profile (redirectionInclusion net h) b D hb
    (redirectionInclusion_positive net h h0)
    (redirectionInclusion_empty net h h0 h1) hD
    (redirection_rawHessian_of_local net h h0 h1 D θ hbound hθ hD hrank) j hj
  have hfirst : arrayCoefficient (redirectionInclusion net h) b 1 =
      ((3+h)/18)*(∑ e, b e) := by
    rw [arrayCoefficient_one]
    simp_rw [redirectionInclusion_singleton net h]
    rw [← Finset.sum_mul, mul_comm]
  rw [hfirst] at hc
  exact hc

theorem redirection_profile_46 (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : 1 ≤ Fintype.card B)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (j : ℕ) (hj : j ≤ Fintype.card E) :
    arrayCoefficient (redirectionInclusion net h) b j ≤
      ((((3+h)/18)*(∑ e, b e))^j/(Nat.factorial j : ℝ))*
        degreeProfile (1/(46*(Fintype.card B : ℝ))) j := by
  have hr := compatible_support_rank net.source net.column net.columnInjective
  have hr' : (Fintype.card E : ℝ) ≤ 2*(Fintype.card B : ℝ) := by exact_mod_cast hr
  have hs' : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast hs
  apply redirection_profile_of_local net h h0 h1 (46*(Fintype.card B : ℝ)) (241/252) _
    (by norm_num) (by linarith) (by nlinarith) b hb j hj
  intro i k o z y v q hadm
  exact conditional_incidence_budget i k o z y v q h h0 h1 hadm

end PoissonReserve.R019
