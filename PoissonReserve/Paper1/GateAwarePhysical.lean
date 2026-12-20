module

public import PoissonReserve.Paper1.GateTilt
public import PoissonReserve.PhysicalRefinedCategories

/-!
# The gate-aware comparison for the concrete marked sampler (P2)

The hypotheses of `gate_aware_bank_comparison` are verified for the physical row factors.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1
open R019

theorem gateSum_eq {B : Type*} [Fintype B] [DecidableEq B] (w : Bool → ℝ) (f : (B → Bool) → ℝ) :
    gateSum w f = ∑ z : B → Bool, (∏ b, w (z b)) * f z := by
  unfold gateSum
  congr!

section network
variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- The gate whose closure lets a row be rescued, if any. -/
def rescueGate (net : RedirectionIncidence E B) (u : B → InjectionState) (e : E) : Option B :=
  match net.requester e with
  | none => none
  | some b => if omittedRow (u b) = net.slot b e then none else some b

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem rescueGateFactor_cases (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (e : E) :
    (rescueGate net u e = none ∧ ∃ K, 0 ≤ K ∧ ∀ c z,
      rescueGateFactor net u q a c r e z = q + a * gateBit (z (net.source e)) + K) ∨
    ∃ b, rescueGate net u e = some b ∧ ∀ c z,
      rescueGateFactor net u q a c r e z =
        q + a * gateBit (z (net.source e)) + c * (1 - gateBit (z b)) := by
  unfold rescueGate rescueGateFactor
  cases h : net.requester e with
  | none => exact Or.inl ⟨rfl, q * r, mul_nonneg hq hr, fun c z => rfl⟩
  | some b =>
    by_cases ho : omittedRow (u b) = net.slot b e
    · exact Or.inl ⟨by simp [ho], q, hq, fun c z => by simp [ho]⟩
    · exact Or.inr ⟨b, by simp [ho], fun c z => by simp [ho]⟩

omit [Fintype E] [Fintype B] [DecidableEq E] in
theorem rescueGate_reads (net : RedirectionIncidence E B) (u : B → InjectionState) (e : E) (b : B)
    (h : rescueGate net u e = some b) : gateReadsEdge net u b e := by
  unfold rescueGate at h
  cases hreq : net.requester e with
  | none => simp [hreq] at h
  | some b' =>
    by_cases ho : omittedRow (u b') = net.slot b' e
    · simp [hreq, ho] at h
    · simp only [hreq, ite_eq_right ho, Option.some.injEq] at h
      subst h
      exact Or.inr ⟨hreq, ho⟩

theorem rescueGate_load (net : RedirectionIncidence E B) (u : B → InjectionState)
    (hu : realizesSupport net u) (b : B) : gateLoad (rescueGate net u) b ≤ 2 := by
  refine le_trans ?_ (rescue_gate_read_two net u hu b)
  unfold gateLoad
  refine Finset.card_le_card fun e he => ?_
  have h : rescueGate net u e = some b := by simpa using he
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rescueGate_reads net u e b h⟩⟩

omit [Fintype E] [Fintype B] [DecidableEq E] in
/-- Opening one gate loses at most the factor `(q+c)/q` on a row read by it, nothing otherwise. -/
theorem rescueGateFactor_ratio (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q c r : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hc : 0 ≤ c) (hr : 0 ≤ r) (e : E) (b : B)
    (z z' : B → Bool) (hz : OpensAt b z z') :
    rescueGateFactor net u q (1 - q) c r e z ≤
      (if rescueGate net u e = some b then (q + c) / q else 1) *
        rescueGateFactor net u q (1 - q) c r e z' := by
  have ha : 0 ≤ 1 - q := by linarith
  have hsrc : gateBit (z (net.source e)) ≤ gateBit (z' (net.source e)) := by
    by_cases hs : net.source e = b
    · rw [hs, hz.1, hz.2.1]; norm_num [gateBit]
    · rw [hz.2.2 _ hs]
  have hs0 := gateBit_bounds (z (net.source e))
  have hmul := mul_le_mul_of_nonneg_left hsrc ha
  rcases rescueGateFactor_cases net u q (1 - q) r hq.le hr e with ⟨hg, K, _, hf⟩ | ⟨b', hg, hf⟩
  · rw [hf, hf, hg]
    simp only [reduceCtorEq, ite_false, one_mul]
    linarith
  · rw [hf, hf, hg]
    by_cases hb : b' = b
    · subst b'
      simp only [ite_true]
      rw [hz.1, hz.2.1]
      have e1 : gateBit false = 0 := rfl
      have e2 : gateBit true = 1 := rfl
      rw [e1, e2]
      have h1 : 1 ≤ (q + c) / q := (one_le_div hq).2 (by linarith)
      have h2 : (q + c) / q * q = q + c := div_mul_cancel₀ _ hq.ne'
      have h3 : 0 ≤ (1 - q) * gateBit (z' (net.source e)) :=
        mul_nonneg ha (hs0.1.trans hsrc)
      nlinarith [mul_le_mul_of_nonneg_right h1 h3]
    · have hne : ¬ (some b' = some b) := fun h => hb (Option.some.inj h)
      rw [ite_eq_right hne, one_mul, hz.2.2 b' hb]
      linarith

theorem rescueGateFactor_prod_ratio (net : RedirectionIncidence E B) (u : B → InjectionState)
    (hu : realizesSupport net u) (q c r : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (b : B) (z z' : B → Bool) (hz : OpensAt b z z') :
    ∏ e, rescueGateFactor net u q (1 - q) c r e z ≤
      ((1 - gateTheta q c) ^ 2)⁻¹ * ∏ e, rescueGateFactor net u q (1 - q) c r e z' := by
  have hF : ∀ e z, 0 ≤ rescueGateFactor net u q (1 - q) c r e z := fun e z =>
    rescueGateFactor_nonneg net u q (1 - q) c r hq.le (by linarith) hc hr e z
  have hκ : (1 - gateTheta q c)⁻¹ = (q + c) / q := by
    unfold gateTheta
    have h1 : q + c ≠ 0 := by positivity
    rw [show 1 - c / (q + c) = q / (q + c) by field_simp; ring, inv_div]
  have h1 : 1 ≤ (q + c) / q := (one_le_div hq).2 (by linarith)
  refine (Finset.prod_le_prod₀ (fun e _ => hF e z) fun e _ =>
    rescueGateFactor_ratio net u q c r hq hq1 hc hr e b z z' hz).trans ?_
  rw [Finset.prod_mul_distrib, ← inv_pow, hκ]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun e _ => hF e z')
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  refine pow_le_pow_right₀ h1 (le_trans (le_of_eq ?_) (rescueGate_load net u hu b))
  unfold gateLoad
  congr!

end network

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- For fixed injections, the category and gate average satisfies theorem (1) of R025. -/
theorem physical_gate_aware_categories (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (u : B → InjectionState) (hu : ∀ e ∈ S, physicalCanonical net u e)
    (d q t r : ℝ) (hd : 0 < d) (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hphys : 2 * (S.card : ℝ) ≤ d + 1) :
    gateSum bernoulliGateWeight (fun g : B → Bool =>
      ∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
        requirementBankPolynomial (bankQ d) q t r (physicalRescueRequirement net (u, (g, η))) S) ≤
    gateBankFactor d q (t / d) S.card *
      gateSum bernoulliGateWeight (fun g : B → Bool =>
        ∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
          ∏ e ∈ S, requirementMajorant (physicalRescueRequirement net (u, (g, η)) e) q (t / d) r) := by
  classical
  set N := restrictIncidence net.toPhysicalIncidence S hS with hN
  have hreal : realizesSupport N u := fun e => hu e.val e.property
  have hc : 0 ≤ t / d := div_nonneg ht hd.le
  have hinj : Set.InjOn net.row (↑S : Set E) := by
    intro e he f hf hef
    by_contra hne
    exact (hS e he f hf hne).1 hef
  let x : (B → Bool) → S → ℝ := fun g e => 1 / 2 * rescueGateFactor N u q (1 - q) 0 r e g
  let y : (B → Bool) → S → ℝ := fun g e =>
    1 / 2 * (rescueGateFactor N u q (1 - q) (t / d) r e g - rescueGateFactor N u q (1 - q) 0 r e g)
  have hxy : ∀ g e, x g e + y g e = 1 / 2 * rescueGateFactor N u q (1 - q) (t / d) r e g :=
    fun g e => by simp only [x, y]; ring
  have hL : ∀ g : B → Bool,
      (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
        requirementBankPolynomial (bankQ d) q t r (physicalRescueRequirement net (u, (g, η))) S) =
      diffEval (rescueBankRho d) 0 (∏ e, (C (x g e + y g e) + C (y g e) * X)) := by
    intro g
    let req : E → Bool → RescueRequirement := fun e a =>
      physicalRescueRequirement net (u, (g, fun _ => a)) e
    have h1 := requirementBankPolynomial_uniform_average (bankQ d) q t r net.row S hinj req
    change (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      requirementBankPolynomial (bankQ d) q t r (fun e => req e (η (net.row e))) S) = _
    rw [h1]
    change subsetTransform (fun k => 1 / bankDenominator d k) _ _ S 0 = _
    rw [subsetTransform_bank_scale d hd.ne', subsetTransform_eq_diffEval, ← Finset.prod_coe_sort S]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    have hX : (∑ a : Bool, (1/2 : ℝ) * requirementOrdinaryPart (req e.val a) q r) = x g e :=
      physical_requirement_category_average net S hS u g e (hu e.val e.property) q 0 r
    have hsum : (∑ a : Bool, (1/2 : ℝ) * requirementOrdinaryPart (req e.val a) q r) +
        (∑ a : Bool, (1/2 : ℝ) * requirementTriggerPart (req e.val a) t) / d = x g e + y g e := by
      rw [requirement_mean_parts, hxy]
      exact physical_requirement_category_average net S hS u g e (hu e.val e.property) q (t / d) r
    have hY : (∑ a : Bool, (1/2 : ℝ) * requirementTriggerPart (req e.val a) t) / d = y g e := by
      linarith
    rw [hsum, hY]
  have hR : ∀ g : B → Bool,
      (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
        ∏ e ∈ S, requirementMajorant (physicalRescueRequirement net (u, (g, η)) e) q (t / d) r) =
      ∏ e, (x g e + y g e) := by
    intro g
    rw [physical_requirement_category_product net S hS u g hu]
    simp_rw [hxy]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  simp_rw [hL, hR]
  have hval : ∀ g e, 0 ≤ x g e ∧ 0 ≤ y g e ∧
      ((∀ b, rescueGate N u e = some b → g b = true) → y g e = 0) ∧
      y g e ≤ gateTheta q (t / d) * (x g e + y g e) := by
    intro g e
    have hx0 : 0 ≤ rescueGateFactor N u q (1 - q) 0 r e g :=
      rescueGateFactor_nonneg N u q (1 - q) 0 r hq.le (by linarith) le_rfl hr e g
    have hb := gateBit_bounds (g (N.source e))
    have hab : 0 ≤ (1 - q) * gateBit (g (N.source e)) := mul_nonneg (by linarith) hb.1
    have hθ := (gateTheta_bounds hq hc).1
    rcases rescueGateFactor_cases N u q (1 - q) r hq.le hr e with ⟨hg, K, hK, hf⟩ | ⟨b, hg, hf⟩
    · have hy : y g e = 0 := by simp only [y, hf]; ring
      have hx : 0 ≤ x g e := by simp only [x]; positivity
      exact ⟨hx, hy.ge, fun _ => hy, by rw [hy, add_zero]; exact mul_nonneg hθ hx⟩
    · have hy : y g e = 1 / 2 * (t / d * (1 - gateBit (g b))) := by simp only [y, hf]; ring
      have hx : x g e = 1 / 2 * (q + (1 - q) * gateBit (g (N.source e))) := by
        simp only [x, hf]; ring
      have hgb := gateBit_bounds (g b)
      have hy1 : 0 ≤ y g e := by
        rw [hy]; exact mul_nonneg (by norm_num) (mul_nonneg hc (by linarith))
      refine ⟨by rw [hx]; linarith, hy1, fun h => ?_, ?_⟩
      · rw [hy, h b hg]; simp [gateBit]
      · have hyu : y g e ≤ t / d / 2 := by rw [hy]; nlinarith
        have hxl : q / 2 ≤ x g e := by rw [hx]; linarith
        unfold gateTheta
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_right hyu hq.le, mul_le_mul_of_nonneg_left hxl hc]
  have hfin := gate_aware_bank_comparison d q (t / d) hd hq hc
    (by rw [Fintype.card_coe]; exact hphys) (rescueGate N u) (rescueGate_load N u hreal) x y
    (fun g e => (hval g e).1) (fun g e => (hval g e).2.1) (fun g e => (hval g e).2.2.1)
    (fun g e => (hval g e).2.2.2) (fun b z z' hz => by
      simp_rw [hxy]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have h := rescueGateFactor_prod_ratio N u hreal q (t / d) r hq hq1 hc hr b z z' hz
      have h2 := mul_le_mul_of_nonneg_left h
        (Finset.prod_nonneg fun (_ : S) _ => (by norm_num : (0 : ℝ) ≤ 1 / 2) :
          0 ≤ ∏ _e : S, (1 / 2 : ℝ))
      linarith)
  rw [Fintype.card_coe] at hfin
  exact hfin

/-- The full auxiliary average with the gate-aware factor `K_j^*`. -/
theorem physical_gate_aware_average (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (d q t r : ℝ) (hd : 0 < d) (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hphys : 2 * (S.card : ℝ) ≤ d + 1) :
    physicalRequirementBankAverage net S d q t r ≤
      gateBankFactor d q (t / d) S.card * physicalRequirementMajorantAverage net S q (t / d) r := by
  classical
  unfold physicalRequirementBankAverage physicalRequirementMajorantAverage
  rw [auxiliary_average_disintegrate, auxiliary_average_disintegrate, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : ∀ e ∈ S, physicalCanonical net u e
  · simp only [ite_eq_left hu]
    have h := mul_le_mul_of_nonneg_left
      (physical_gate_aware_categories net S hS u hu d q t r hd hq hq1 ht hr hphys)
      (injectionProductWeight_probability.1 u)
    rw [gateSum_eq, gateSum_eq] at h
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc _ ≤ _ := h
      _ = _ := by rw [mul_left_comm]; rfl
  · simp only [ite_eq_right hu, mul_zero, Finset.sum_const_zero, le_refl]

end PoissonReserve.Paper1
