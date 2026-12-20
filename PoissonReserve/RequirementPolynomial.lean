module

public import PoissonReserve.RescueRequirementAverages
public import PoissonReserve.PositiveBankPolynomial


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def requirementOrdinaryPart (req : RescueRequirement) (q r : ℝ) : ℝ :=
  requirementMajorant req q 0 r

def requirementTriggerPart (req : RescueRequirement) (t : ℝ) : ℝ :=
  if req = .trigger then t else 0

theorem requirement_parts (req : RescueRequirement) (q t r : ℝ) :
    requirementOrdinaryPart req q r + requirementTriggerPart req t =
      requirementMajorant req q t r := by
  cases req <;> simp [requirementOrdinaryPart,requirementTriggerPart,requirementMajorant]

theorem requirement_ordinary_trigger (q r : ℝ) :
    requirementOrdinaryPart .trigger q r = 0 := rfl

variable {E : Type*} [DecidableEq E]

theorem requirement_transform_term_zero (c : ℕ → ℝ) (req : E → RescueRequirement)
    (q t r : ℝ) (S T : Finset E) (hT : T ⊆ S)
    (hne : T ≠ S.filter (fun e => req e = .trigger)) :
    c T.card * (∏ e ∈ T, requirementTriggerPart (req e) t) *
      ∏ e ∈ S \ T, requirementOrdinaryPart (req e) q r = 0 := by
  by_contra hh
  have hy : (∏ e ∈ T, requirementTriggerPart (req e) t) ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_mul] at hh
    exact hh rfl
  have hx : (∏ e ∈ S \ T, requirementOrdinaryPart (req e) q r) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hh
    exact hh rfl
  apply hne
  ext e
  constructor
  · intro he
    refine Finset.mem_filter.mpr ⟨hT he,?_⟩
    by_contra hn
    apply hy
    apply Finset.prod_eq_zero he
    simp [requirementTriggerPart,hn]
  · intro he
    obtain ⟨hes,het⟩ := Finset.mem_filter.mp he
    by_contra hn
    apply hx
    apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hes,hn⟩)
    rw [het,requirement_ordinary_trigger]

theorem requirement_ordinary_nontrigger (req : RescueRequirement) (q t r : ℝ)
    (hn : req ≠ .trigger) : requirementOrdinaryPart req q r = requirementMajorant req q t r := by
  simpa only [requirementTriggerPart,ite_eq_right hn,add_zero] using requirement_parts req q t r

theorem requirement_transform (c : ℕ → ℝ) (req : E → RescueRequirement)
    (q t r : ℝ) (S : Finset E) :
    subsetTransform c (fun e => requirementOrdinaryPart (req e) q r)
      (fun e => requirementTriggerPart (req e) t) S 0 =
    c ((S.filter (fun e => req e = .trigger)).card) *
      ∏ e ∈ S, requirementMajorant (req e) q t r := by
  let F := S.filter (fun e => req e = .trigger)
  have hf : F ⊆ S := Finset.filter_subset _ _
  unfold subsetTransform
  simp only [Nat.zero_add]
  rw [Finset.sum_eq_single F]
  · have hy : (∏ e ∈ F, requirementTriggerPart (req e) t) =
        ∏ e ∈ F, requirementMajorant (req e) q t r := by
      apply Finset.prod_congr rfl
      intro e he
      have ht := (Finset.mem_filter.mp he).2
      simp [ht,requirementTriggerPart,requirementMajorant]
    have hx : (∏ e ∈ S \ F, requirementOrdinaryPart (req e) q r) =
        ∏ e ∈ S \ F, requirementMajorant (req e) q t r := by
      apply Finset.prod_congr rfl
      intro e he
      apply requirement_ordinary_nontrigger
      exact fun ht => (Finset.mem_sdiff.mp he).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1,ht⟩)
    rw [hy,hx,mul_assoc,mul_comm (∏ e ∈ F, requirementMajorant (req e) q t r),
      Finset.prod_sdiff hf]
  · intro T hT hne
    exact requirement_transform_term_zero c req q t r S T (Finset.mem_powerset.mp hT) hne
  · intro h
    exact (h (Finset.mem_powerset.mpr hf)).elim

end PoissonReserve.R019
