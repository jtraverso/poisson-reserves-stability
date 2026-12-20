module

public import PoissonReserve.PhysicalRedirection
public import PoissonReserve.CoordinateEvents


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

def restrictIncidence (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) : RedirectionIncidence S B where
  source e := net.source e.val
  requester e := net.requester e.val
  column e := net.column e.val
  slot b e := net.slot b e.val
  noLoop e := net.noLoop e.val
  columnInjective e f hs hc := by
    apply Subtype.ext
    by_contra hef
    have hcomp := hS e.val e.property f.val f.property hef
    rcases hcomp.2 with hn | hn
    · exact hn hs
    · exact hn hc
  rowInjective b e f he hf hslot := by
    apply Subtype.ext
    by_contra hef
    exact (hS e.val e.property f.val f.property hef).1 ((net.rowSlot b e.val f.val he hf).mp hslot)

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem compatible_row_injective (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) :
    Function.Injective (fun e : S => net.row e.val) := by
  intro e f hrow
  apply Subtype.ext
  by_contra hef
  exact (hS e.val e.property f.val f.property hef).1 hrow

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem physicalRowRate_restrict (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) (h : ℝ) (e : S) :
    physicalRowRate net h (net.row e.val) = rowRate (restrictIncidence net S hS) h e := by
  have hr := net.requesterShared e.val
  cases he : net.requester e.val with
  | none => simp [he] at hr; simp [physicalRowRate, hr, rowRate, restrictIncidence, he]
  | some b => simp [he] at hr; simp [physicalRowRate, hr, rowRate, restrictIncidence, he]

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R] in
theorem rowSelected_oriented_mass (rate : ℝ) (omits label : Bool) :
    (∑ z, if rowSelected omits (orientChoice label z) then rowChoiceWeight rate z else 0) =
      (1+rate*(if omits then 1 else 0))/2 := by
  cases omits <;> cases label <;>
    simp [rowSelected, orientChoice, rowChoiceWeight, Fintype.sum_prod_type] <;> ring

omit [Fintype E] [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
theorem physicalEdgeSelected_restricted_mass (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) (u : B → InjectionState) (h : ℝ) (e : S) :
    (∑ z, if physicalEdgeSelected net u e.val z then rowChoiceWeight (physicalRowRate net h (net.row e.val)) z else 0) =
      ∑ z, if edgeSelected (restrictIncidence net S hS) u e z then
        rowChoiceWeight (rowRate (restrictIncidence net S hS) h e) z else 0 := by
  rw [physicalRowRate_restrict net S hS h e, edgeSelected_mass]
  by_cases he : injectionRow (u (net.source e.val)) (net.column e.val) = net.slot (net.source e.val) e.val
  · simp only [physicalEdgeSelected, he, true_and]
    rw [rowSelected_oriented_mass]
    simp only [sourceRealizes, restrictIncidence, he, ite_true]
    rfl
  · simp [physicalEdgeSelected, sourceRealizes, restrictIncidence, he]

def physicalRestrictionOutput (net : PhysicalIncidence E B R) (S : Finset E)
    (ω : PhysicalSample B R) : Finset S :=
  coordinateOutput (fun e : S => net.row e.val) (fun e => physicalEdgeSelected net ω.1 e.val) ω.2

omit [Fintype E] in
/-- Restricting one physical sampler to any compatible support gives exactly the
independent-row law used in the curvature computation. -/
theorem physicalRestriction_inclusion (net : PhysicalIncidence E B R) (S : Finset E)
    (hS : compatibleSet (physicalCompatible net) S) (h : ℝ) (A : Finset S) :
    inclusionMass (physicalWeight net h) (physicalRestrictionOutput net S) A =
      redirectionInclusion (restrictIncidence net S hS) h A := by
  have hi := compatible_row_injective net S hS
  calc
    _ = ∑ u : B → InjectionState, injectionProductWeight u *
        inclusionMass (productChoiceWeight (fun r => rowChoiceWeight (physicalRowRate net h r)))
          (coordinateOutput (fun e : S => net.row e.val) (fun e => physicalEdgeSelected net u e.val)) A := by
      unfold inclusionMass physicalWeight physicalRestrictionOutput
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp
    _ = ∑ u : B → InjectionState, injectionProductWeight u *
        inclusionMass (productChoiceWeight (fun e => rowChoiceWeight (rowRate (restrictIncidence net S hS) h e)))
          (selectedChoices (edgeSelected (restrictIncidence net S hS) u)) A := by
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      rw [coordinate_inclusion _ _ _ A (fun _ _ _ _ hef => hi hef)
        (fun r => rowChoiceWeight_total (physicalRowRate net h r)),
        productChoice_inclusion_normalized _ _ A (fun e => rowChoiceWeight_total _)]
      apply Finset.prod_congr rfl
      intro e _
      exact physicalEdgeSelected_restricted_mass net S hS u h e
    _ = _ := (redirectionInclusion_disintegrate (restrictIncidence net S hS) h A).symm

theorem physicalInclusion_image (net : PhysicalIncidence E B R) (S : Finset E)
    (h : ℝ) (A : Finset S) :
    physicalInclusion net h (A.image Subtype.val) =
      inclusionMass (physicalWeight net h) (physicalRestrictionOutput net S) A := by
  unfold physicalInclusion inclusionMass
  apply Finset.sum_congr rfl
  intro ω _
  have hevent : A.image Subtype.val ⊆ physicalOutput net ω ↔ A ⊆ physicalRestrictionOutput net S ω := by
    simp only [Finset.subset_iff, physicalOutput, physicalRestrictionOutput, coordinateOutput,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hh e he
      exact hh ⟨e, he, rfl⟩
    · intro hh e he
      obtain ⟨f, hf, rfl⟩ := he
      exact hh hf
  simp only [hevent]


theorem physicalInclusion_singleton (net : PhysicalIncidence E B R) (h : ℝ) (e : E) :
    physicalInclusion net h {e} = (3+h)/18 := by
  have hS : compatibleSet (physicalCompatible net) ({e} : Finset E) := by
    intro f hf g hg hfg
    simp only [Finset.mem_singleton] at hf hg
    exact (hfg (hf.trans hg.symm)).elim
  let es : ({e} : Finset E) := ⟨e, Finset.mem_singleton_self _⟩
  have hi : ({es} : Finset ({e} : Finset E)).image Subtype.val = {e} := by simp [es]
  rw [← hi, physicalInclusion_image, physicalRestriction_inclusion net {e} hS]
  exact redirectionInclusion_singleton (restrictIncidence net {e} hS) h es

theorem physical_marginal (net : PhysicalIncidence E B R) (h : ℝ) (e : E) :
    marginalMass (physicalWeight net h) (physicalOutput net) e = (3+h)/18 :=
  physicalInclusion_singleton net h e

end PoissonReserve.R019
