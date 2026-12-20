module

public import PoissonReserve.RedirectionRequirements
public import PoissonReserve.PhysicalRowAverages
public import PoissonReserve.RepairGateComparison


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

theorem repair_requirement_category_average (shared : Bool) (available opened : Bool → Bool)
    (target : Bool) (q rate : ℝ) (ha : available target = true) :
    (∑ chosen : Bool, (1/2 : ℝ) * repairRequirementMajorant
      (rescueRequirement shared available opened chosen target) chosen target q rate) =
      (q+(1-q)*gateBit (opened target)+q*rate*(if available (!target) then 0 else 1))/2 := by
  cases shared <;> cases target <;>
    cases h0 : available false <;> cases h1 : available true <;>
    cases h2 : opened false <;> cases h3 : opened true <;>
    simp_all [rescueRequirement,repairRequirementMajorant,gateBit] <;> ring

variable {E B R : Type*} [Fintype B] [DecidableEq E] [DecidableEq R]

/-- Exact category average for the actual R_h row requirements. -/
theorem physical_repair_category_average (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (u : B → InjectionState) (g : B → Bool) (e : S)
    (he : physicalCanonical net u e.val) (q h : ℝ) :
    (∑ a : Bool,(1/2 : ℝ)*physicalRepairMajorant net (u,(g,fun _ => a)) q h e.val)=
      (1/2 : ℝ)*repairGateFactor (restrictIncidence net.toPhysicalIncidence S hS) u q (1-q) h e g := by
  let θ : MarkedAuxiliary B R := (u,(g,fun _ => false))
  have ha := marked_own_available net u e.val he
  change (∑ a : Bool,(1/2 : ℝ)*repairRequirementMajorant
    (rescueRequirement (net.rowShared (net.row e.val)) (markedRowAvailable net u (net.row e.val))
      (markedRowOpened net θ (net.row e.val)) a (net.label e.val)) a (net.label e.val) q
      (physicalRowRate net.toPhysicalIncidence h (net.row e.val))) = _
  rw [repair_requirement_category_average _ _ _ _ q _ ha,marked_own_opened net θ e.val he]
  change (q+(1-q)*(if g (net.source e.val) then 1 else 0)+
    q*(if net.rowShared (net.row e.val) then h else h/3)*
      (if markedRowAvailable net u (net.row e.val) (!net.label e.val) then 0 else 1))/2 =
    (1/2 : ℝ)*(q+(1-q)*(if g (net.source e.val) then 1 else 0)+h*q*
      match net.requester e.val with
      | none => 1/3
      | some b => if omittedRow (u b)=net.slot b e.val then 1 else 0)
  have hshared := net.requesterShared e.val
  cases hreq : net.requester e.val with
  | none =>
      have hrow : net.rowShared (net.row e.val)=false := by
        simpa only [hreq,Option.isSome_none] using hshared.symm
      rw [hrow,marked_other_available_none net u e.val hreq]
      simp only [Bool.false_eq_true,ite_false,mul_one]
      ring
  | some b =>
      have hrow : net.rowShared (net.row e.val)=true := by
        simpa only [hreq,Option.isSome_some] using hshared.symm
      by_cases ho : omittedRow (u b)=net.slot b e.val
      · rw [hrow,marked_other_available_omitted net u e.val b hreq ho]
        simp only [ite_true,Bool.false_eq_true,ite_false,ho,mul_one]
        ring
      · rw [hrow,marked_other_available_present net u e.val b hreq ho]
        simp only [ite_true,ite_eq_right ho,mul_zero,add_zero]
        ring

variable [Fintype E] [Fintype R] [DecidableEq B]

omit [Fintype E] [DecidableEq B] in
theorem physical_repair_category_product (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (u : B → InjectionState) (g : B → Bool) (hu : ∀e∈S,physicalCanonical net u e)
    (q h : ℝ) :
    (∑η : R → Bool,productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
      ∏e∈S,physicalRepairMajorant net (u,(g,η)) q h e) =
      (1/2 : ℝ)^S.card *
        ∏e : S,repairGateFactor (restrictIncidence net.toPhysicalIncidence S hS) u q (1-q) h e g := by
  let f : E → Bool → ℝ := fun e a => physicalRepairMajorant net (u,(g,fun _ => a)) q h e
  have hinj : Set.InjOn net.row (↑S : Set E) := by
    intro e he f hf hef
    by_contra hne
    exact (hS e he f hf hne).1 hef
  change (∑η : R → Bool,productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
    ∏e∈S,f e (η (net.row e))) = _
  rw [uniform_coordinate_product net.row S hinj f]
  rw [←Finset.prod_coe_sort S (fun e => ∑a : Bool,(1/2 : ℝ)*f e a)]
  have hrow (e : S) : (∑a : Bool,(1/2 : ℝ)*f e.val a)=
      (1/2 : ℝ)*repairGateFactor (restrictIncidence net.toPhysicalIncidence S hS) u q (1-q) h e g :=
    physical_repair_category_average net S hS u g e (hu e.val e.property) q h
  simp_rw [hrow]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe]

def physicalRepairMajorantAverage (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (q h : ℝ) : ℝ := by
  classical
  exact ∑θ : MarkedAuxiliary B R,markedAuxiliaryWeight θ *
    (if ∀e∈S,physicalCanonical net θ.1 e then ∏e∈S,physicalRepairMajorant net θ q h e else 0)

/-- Exact integration over categories, Bernoulli gates, and six injections. -/
theorem physical_repair_auxiliary_average (net : CompletePhysicalIncidence E B R)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (q h : ℝ) :
    physicalRepairMajorantAverage net S q h =
      repairGateAverage (restrictIncidence net.toPhysicalIncidence S hS) q (1-q) h := by
  classical
  unfold physicalRepairMajorantAverage repairGateAverage
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type]
  by_cases hu : ∀e∈S,physicalCanonical net u e
  · have hr : realizesSupport (restrictIncidence net.toPhysicalIncidence S hS) u :=
      fun e => hu e.val e.property
    rw [ite_eq_left hr]
    simp only [ite_eq_left hu]
    unfold gateExpectation ReadTwo.independentMean
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    have hcat := physical_repair_category_product net S hS u g hu q h
    have hw : productChoiceWeight (fun _p : B => fun z : Bool => if z then (3/4 : ℝ) else 1/4) g=
        ∏b,bernoulliGateWeight (g b) := rfl
    calc
      _ = (injectionProductWeight u * ∏b,bernoulliGateWeight (g b)) *
          (∑η : R → Bool,productChoiceWeight (fun _r : R => fun _a : Bool => (1/2 : ℝ)) η *
            ∏e∈S,physicalRepairMajorant net (u,(g,η)) q h e) := by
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
  · have hr : ¬realizesSupport (restrictIncidence net.toPhysicalIncidence S hS) u := by
      intro hr
      exact hu (fun e he => hr ⟨e,he⟩)
    rw [ite_eq_right hr]
    simp only [ite_eq_right hu,mul_zero,Finset.sum_const_zero]

end PoissonReserve.R019
