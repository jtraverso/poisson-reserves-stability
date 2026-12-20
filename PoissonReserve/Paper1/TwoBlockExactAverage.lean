module

public import PoissonReserve.Paper1.TwoSevenLocal
public import PoissonReserve.PhysicalCategoryProducts

@[expose] public section

/-!
# Auxiliary averages of per-edge requirement functions

`exactAv net T F` averages, over the marked auxiliary law, the product over a set `T` of
per-edge functions `F e` of the requirement of `e` and of the indicator that the row category
chose the side of `e`, with the canonical-injection guard. On a compatible set it equals a gate
average on the restricted incidence, which factors over the blocks (`exactAv_factor`).
-/

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

set_option linter.unusedSectionVars false

/-- A per-edge function read at the auxiliary `θ`. -/
def reqVal {E B R : Type*} [Fintype B] [DecidableEq R]
    (net : CompletePhysicalIncidence E B R) (θ : MarkedAuxiliary B R)
    (f : RescueRequirement → Bool → ℝ) (e : E) : ℝ :=
  f (physicalRescueRequirement net θ e) (decide (θ.2.2 (net.row e) = net.label e))

/-- The guarded auxiliary average of a product of per-edge functions. -/
def exactAv {E B R : Type*} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (net : CompletePhysicalIncidence E B R) (T : Finset E)
    (F : E → RescueRequirement → Bool → ℝ) : ℝ := by
  classical
  exact ∑ θ : MarkedAuxiliary B R, markedAuxiliaryWeight θ *
    (if ∀ e ∈ T, physicalCanonical net θ.1 e then ∏ e ∈ T, reqVal net θ (F e) e else 0)

/-- The factor of an edge whose own block has gate `β`, when the row chose its side. -/
def fA (F : RescueRequirement → Bool → ℝ) (β : Bool) : ℝ :=
  if β then F .retained true else F (.ordinary false) true

/-- Private edge. -/
def fPv (F : RescueRequirement → Bool → ℝ) (β : Bool) : ℝ := fA F β + F (.ordinary true) false

/-- Shared edge whose other side is omitted by the injection of the requesting block. -/
def fSo (F : RescueRequirement → Bool → ℝ) (β : Bool) : ℝ := fA F β + F (.ordinary false) false

/-- Shared edge whose other side is present; `β'` is the gate of the requesting block. -/
def fSp (F : RescueRequirement → Bool → ℝ) (β β' : Bool) : ℝ :=
  fA F β + if β' then F .impossible false else F .trigger false

/-- The two-category average of one row. -/
theorem cat_avg (F : RescueRequirement → Bool → ℝ) (shared : Bool) (available opened : Bool → Bool)
    (target : Bool) (ha : available target = true)
    (hp : shared = false → available (!target) = false) :
    (∑ a : Bool, (1/2 : ℝ) * F (rescueRequirement shared available opened a target)
      (decide (a = target))) =
    (1/2 : ℝ) * ((if opened target then F .retained true else F (.ordinary false) true) +
      if available (!target) then
        (if shared && !opened (!target) then F .trigger false else F .impossible false)
      else F (.ordinary (!shared)) false) := by
  cases shared <;> cases target <;>
    cases h0 : available false <;> cases h1 : available true <;>
    cases h2 : opened false <;> cases h3 : opened true <;>
    simp_all [rescueRequirement] <;> ring

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- The edge factor of the restricted incidence. -/
def genFactor {X : Type*} (N : RedirectionIncidence X B) (u : B → InjectionState)
    (F : X → RescueRequirement → Bool → ℝ) (e : X) (z : B → Bool) : ℝ :=
  fA (F e) (z (N.source e)) +
    match N.requester e with
    | none => F e (.ordinary true) false
    | some b => if omittedRow (u b) = N.slot b e then F e (.ordinary false) false
        else if z b then F e .impossible false else F e .trigger false

/-- The edge function read at the requesting block. -/
def genG {X : Type*} (N : RedirectionIncidence X B) (F : X → RescueRequirement → Bool → ℝ)
    (e : X) (x : InjectionState) (z : B → Bool) : ℝ :=
  fA (F e) (z (N.source e)) +
    match N.requester e with
    | none => F e (.ordinary true) false
    | some b => omitSel x (N.slot b e) (F e (.ordinary false) false)
        (if z b then F e .impossible false else F e .trigger false)

theorem exact_category_average (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (u : B → InjectionState) (g : B → Bool) (e : S) (he : physicalCanonical net u e.val)
    (F : RescueRequirement → Bool → ℝ) :
    (∑ a : Bool, (1/2 : ℝ) * reqVal net (u, (g, fun _ => a)) F e.val) =
      (1/2 : ℝ) * genFactor (restrictIncidence net.toPhysicalIncidence S hS) u
        (fun _ => F) e g := by
  let θ : MarkedAuxiliary B R := (u, (g, fun _ => false))
  have ha := marked_own_available net u e.val he
  have hp : net.rowShared (net.row e.val) = false →
      markedRowAvailable net u (net.row e.val) (!net.label e.val) = false := by
    intro hprivate
    cases hreq : net.requester e.val with
    | none => exact marked_other_available_none net u e.val hreq
    | some b =>
        have hshared := net.requesterShared e.val
        simp only [hreq, Option.isSome_some, hprivate] at hshared
        cases hshared
  change (∑ a : Bool, (1/2 : ℝ) * F
    (rescueRequirement (net.rowShared (net.row e.val)) (markedRowAvailable net u (net.row e.val))
      (markedRowOpened net θ (net.row e.val)) a (net.label e.val))
      (decide (a = net.label e.val))) = _
  rw [cat_avg F _ _ _ _ ha hp, marked_own_opened net θ e.val he]
  change (1/2 : ℝ) * ((if g (net.source e.val) then F .retained true else F (.ordinary false) true) +
    if markedRowAvailable net u (net.row e.val) (!net.label e.val) then
      (if net.rowShared (net.row e.val) && !markedRowOpened net θ (net.row e.val) (!net.label e.val)
        then F .trigger false else F .impossible false)
    else F (.ordinary (!net.rowShared (net.row e.val))) false) =
    (1/2 : ℝ) * (fA F (g (net.source e.val)) +
      match net.requester e.val with
      | none => F (.ordinary true) false
      | some b => if omittedRow (u b) = net.slot b e.val then F (.ordinary false) false
          else if g b then F .impossible false else F .trigger false)
  have hshared := net.requesterShared e.val
  cases hreq : net.requester e.val with
  | none =>
      have hrow : net.rowShared (net.row e.val) = false := by
        simpa only [hreq, Option.isSome_none] using hshared.symm
      rw [hp hrow, hrow]
      simp [fA]
  | some b =>
      have hrow : net.rowShared (net.row e.val) = true := by
        simpa only [hreq, Option.isSome_some] using hshared.symm
      by_cases ho : omittedRow (u b) = net.slot b e.val
      · rw [hrow, marked_other_available_omitted net u e.val b hreq ho]
        simp [fA, ho]
      · rw [hrow, marked_other_available_present net u e.val b hreq ho,
          marked_other_opened net θ e.val b hreq ho]
        cases hg : g b <;> simp [fA, ho, hg, θ]

theorem exact_category_product (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (u : B → InjectionState) (g : B → Bool) (hu : ∀ e ∈ S, physicalCanonical net u e)
    (F : E → RescueRequirement → Bool → ℝ) :
    (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      ∏ e ∈ S, reqVal net (u, (g, η)) (F e) e) =
      (1/2 : ℝ) ^ S.card *
        ∏ e : S, genFactor (restrictIncidence net.toPhysicalIncidence S hS) u
          (fun x => F x.val) e g := by
  let f : E → Bool → ℝ := fun e a => reqVal net (u, (g, fun _ => a)) (F e) e
  have hinj : Set.InjOn net.row (↑S : Set E) := by
    intro e he f hf hef
    by_contra hne
    exact (hS e he f hf hne).1 hef
  change (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
    ∏ e ∈ S, f e (η (net.row e))) = _
  rw [uniform_coordinate_product net.row S hinj f]
  rw [← Finset.prod_coe_sort S (fun e => ∑ a : Bool, (1/2 : ℝ) * f e a)]
  have hrow (e : S) : (∑ a : Bool, (1/2 : ℝ) * f e.val a) =
      (1/2 : ℝ) * genFactor (restrictIncidence net.toPhysicalIncidence S hS) u
        (fun x => F x.val) e g :=
    exact_category_average net S hS u g e (hu e.val e.property) (F e.val)
  simp_rw [hrow]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- On a compatible set, the guarded average is the factored gate average of the restriction. -/
theorem exactAv_factor (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (F : E → RescueRequirement → Bool → ℝ) :
    exactAv net S F =
      (1/2 : ℝ) ^ S.card * gateExpectation (fun z =>
        tsPriv (restrictIncidence net.toPhysicalIncidence S hS)
          (genG (restrictIncidence net.toPhysicalIncidence S hS) (fun x => F x.val)) z *
        ∏ b, ((1/6 : ℝ) * ∑ x, tsBlock (restrictIncidence net.toPhysicalIncidence S hS)
          (genG (restrictIncidence net.toPhysicalIncidence S hS) (fun x => F x.val)) b z x)) := by
  classical
  set N := restrictIncidence net.toPhysicalIncidence S hS with hN
  have hstep : exactAv net S F = ∑ u : B → InjectionState, injectionProductWeight u *
      (if realizesSupport N u then (1/2 : ℝ) ^ Fintype.card S *
        gateExpectation (fun z => ∏ e, genFactor N u (fun x => F x.val) e z) else 0) := by
    unfold exactAv
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [Fintype.sum_prod_type]
    by_cases hu : ∀ e ∈ S, physicalCanonical net u e
    · have hr : realizesSupport N u := fun e => hu e.val e.property
      rw [if_pos hr]
      simp only [if_pos hu]
      unfold gateExpectation ReadTwo.independentMean
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      have hcat := exact_category_product net S hS u g hu F
      have hw : productChoiceWeight (fun _p : B => fun z : Bool => if z then (3/4 : ℝ) else 1/4) g =
          ∏ b, bernoulliGateWeight (g b) := rfl
      calc
        _ = (injectionProductWeight u * ∏ b, bernoulliGateWeight (g b)) *
            (∑ η : R → Bool, productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
              ∏ e ∈ S, reqVal net (u, (g, η)) (F e) e) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro η _
          unfold markedAuxiliaryWeight
          rw [hw]
          ring
        _ = _ := by
          rw [hcat]
          simp only [Fintype.card_coe]
          ring
    · have hr : ¬ realizesSupport N u := by
        intro hr
        exact hu (fun e he => hr ⟨e, he⟩)
      rw [if_neg hr]
      simp only [if_neg hu, mul_zero, Finset.sum_const_zero]
  rw [hstep]
  have h := ts_average N (genG N (fun x => F x.val))
    (fun u e z => genFactor N u (fun x => F x.val) e z) (by
      intro u e z
      cases h : N.requester e <;> simp [genFactor, genG, omitSel, h])
  simpa only [Fintype.card_coe] using h

end PoissonReserve.Paper1
