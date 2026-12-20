module

public import PoissonReserve.RedirectionNetwork


@[expose] public section

noncomputable section

open scoped BigOperators

namespace PoissonReserve.R019

open PoissonReserve.R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

def sourceRealizes (net : RedirectionIncidence E B) (u : B → InjectionState) (e : E) : Prop :=
  injectionRow (u (net.source e)) (net.column e) = net.slot (net.source e) e

instance (net : RedirectionIncidence E B) (u : B → InjectionState) (e : E) :
    Decidable (sourceRealizes net u e) := by unfold sourceRealizes; infer_instance

def privateMultiplier (net : RedirectionIncidence E B) (h : ℝ) (e : E) : ℝ :=
  match net.requester e with | none => 1+h/3 | some _ => 1

def incomingMultiplier (net : RedirectionIncidence E B) (u : B → InjectionState)
    (h : ℝ) (e : E) (b : B) : ℝ :=
  if net.requester e = some b then 1+h*(if omittedRow (u b) = net.slot b e then 1 else 0) else 1

def rowMultiplier (net : RedirectionIncidence E B) (u : B → InjectionState)
    (h : ℝ) (e : E) : ℝ :=
  1+rowRate net h e*(if omittedAt net u e then 1 else 0)

omit [Fintype E] [DecidableEq E] in
theorem rowMultiplier_split (net : RedirectionIncidence E B) (u : B → InjectionState)
    (h : ℝ) (e : E) :
    rowMultiplier net u h e = privateMultiplier net h e * ∏ b, incomingMultiplier net u h e b := by
  cases ht : net.requester e with
  | none => simp [rowMultiplier, rowRate, omittedAt, privateMultiplier, incomingMultiplier, ht]
  | some b => simp [rowMultiplier, rowRate, omittedAt, privateMultiplier, incomingMultiplier, ht]

omit [Fintype E] [Fintype B] [DecidableEq E] in
theorem incomingMultiplier_reindex (net : RedirectionIncidence E B) (u : B → InjectionState)
    (h : ℝ) (A : Finset E) (b : B) :
    (∏ e ∈ A, incomingMultiplier net u h e b) =
      ∏ r ∈ blockIncomingRows net A b, (1+h*(if omittedRow (u b) = r then 1 else 0)) := by
  unfold blockIncomingRows
  rw [Finset.prod_image]
  · simp [incomingEdges, Finset.prod_filter, incomingMultiplier]
  · intro e he f hf hef
    exact net.rowInjective b e f (Or.inr (Finset.mem_filter.mp he).2)
      (Or.inr (Finset.mem_filter.mp hf).2) hef

omit [Fintype E] [DecidableEq E] in
theorem rowMultiplier_product (net : RedirectionIncidence E B) (u : B → InjectionState)
    (h : ℝ) (A : Finset E) :
    (∏ e ∈ A, rowMultiplier net u h e) =
      (∏ e ∈ A, privateMultiplier net h e) *
        ∏ b, (1+h*(if omittedRow (u b) ∈ blockIncomingRows net A b then 1 else 0)) := by
  simp_rw [rowMultiplier_split]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  rw [incomingMultiplier_reindex, omission_product]

omit [Fintype E] [Fintype B] [DecidableEq E] in
theorem all_assignments_iff (net : RedirectionIncidence E B) (u : B → InjectionState)
    (A : Finset E) :
    (∀ b, realizesAssignments (blockAssignments net A b) (u b)) ↔
      ∀ e ∈ A, sourceRealizes net u e := by
  constructor
  · intro hu e he
    exact hu (net.source e) (net.column e, net.slot (net.source e) e)
      (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩)
  · intro hu b p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨heA, heb⟩ := Finset.mem_filter.mp he
    simpa [sourceRealizes, heb] using hu e heA

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem edgeSelected_mass (net : RedirectionIncidence E B) (u : B → InjectionState)
    (h : ℝ) (e : E) :
    (∑ z, if edgeSelected net u e z then rowChoiceWeight (rowRate net h e) z else 0) =
      if sourceRealizes net u e then rowMultiplier net u h e / 2 else 0 := by
  by_cases he : sourceRealizes net u e
  · simp only [edgeSelected, sourceRealizes] at he ⊢
    simp only [he, true_and, ite_true]
    exact rowSelected_mass _ _
  · simp only [edgeSelected, sourceRealizes] at he ⊢
    simp [he]

omit [Fintype B] [DecidableEq B] in
theorem conditional_redirection_inclusion (net : RedirectionIncidence E B)
    (u : B → InjectionState) (h : ℝ) (A : Finset E) :
    PoissonReserve.inclusionMass (productChoiceWeight (fun e => rowChoiceWeight (rowRate net h e)))
      (selectedChoices (edgeSelected net u)) A =
      if ∀ e ∈ A, sourceRealizes net u e then
        (1/2 : ℝ)^A.card * ∏ e ∈ A, rowMultiplier net u h e else 0 := by
  rw [productChoice_inclusion_normalized _ _ A (fun e => rowChoiceWeight_total (rowRate net h e))]
  simp_rw [edgeSelected_mass]
  rw [Finset.prod_ite_zero]
  split_ifs
  · simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  · rfl

def inclusionPrefactor (net : RedirectionIncidence E B) (h : ℝ) (A : Finset E) : ℝ :=
  (1/2 : ℝ)^A.card * ∏ e ∈ A, privateMultiplier net h e

theorem redirectionInclusion_disintegrate (net : RedirectionIncidence E B)
    (h : ℝ) (A : Finset E) :
    redirectionInclusion net h A =
      ∑ u : B → InjectionState, injectionProductWeight u *
        PoissonReserve.inclusionMass (productChoiceWeight (fun e => rowChoiceWeight (rowRate net h e)))
          (selectedChoices (edgeSelected net u)) A := by
  unfold redirectionInclusion PoissonReserve.inclusionMass redirectionWeight redirectionOutput
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp

theorem redirectionInclusion_injectionSum (net : RedirectionIncidence E B)
    (h : ℝ) (A : Finset E) :
    redirectionInclusion net h A = inclusionPrefactor net h A *
      productInjectionMoment (blockAssignments net A) (blockIncomingRows net A) h := by
  rw [redirectionInclusion_disintegrate]
  simp_rw [conditional_redirection_inclusion, rowMultiplier_product]
  unfold productInjectionMoment inclusionPrefactor injectionProductWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hpoint : ∀ b, (if realizesAssignments (blockAssignments net A b) (u b) then
        (1/6 : ℝ)*(1+h*(if omittedRow (u b) ∈ blockIncomingRows net A b then 1 else 0)) else 0) =
      (1/6 : ℝ)*(if realizesAssignments (blockAssignments net A b) (u b) then
        (1+h*(if omittedRow (u b) ∈ blockIncomingRows net A b then 1 else 0)) else 0) := by
    intro b
    split_ifs <;> simp
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_zero]
  have hiff := all_assignments_iff net u A
  simp only [Finset.mem_univ, forall_const] at *
  simp only [hiff]
  split_ifs <;> ring

theorem redirectionInclusion_factorization (net : RedirectionIncidence E B)
    (h : ℝ) (A : Finset E) :
    redirectionInclusion net h A = inclusionPrefactor net h A *
      ∏ b, blockFactor (outgoingEdges net.source A b).card (incomingEdges net.requester A b).card h := by
  rw [redirectionInclusion_injectionSum,
    independent_injection_factorization _ _ (blockAssignments_compatible net A)]
  simp_rw [blockAssignments_card, blockIncomingRows_card]

theorem redirectionInclusion_positive (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (A : Finset E) : 0 < redirectionInclusion net h A := by
  rw [redirectionInclusion_injectionSum,
    independent_injection_factorization _ _ (blockAssignments_compatible net A)]
  apply mul_pos
  · unfold inclusionPrefactor
    apply mul_pos (pow_pos (by norm_num) _)
    apply Finset.prod_pos
    intro e _
    unfold privateMultiplier
    split <;> positivity
  · apply Finset.prod_pos
    intro b _
    exact blockFactor_positive _ _ h (blockAssignments_compatible net A b).1 h0

omit [Fintype E] [Fintype B] [DecidableEq E] in
theorem singleton_block_factor (net : RedirectionIncidence E B) (h : ℝ) (e : E) (b : B) :
    blockFactor (outgoingEdges net.source {e} b).card (incomingEdges net.requester {e} b).card h =
      (if net.source e = b then 1/3 else 1) *
        (if net.requester e = some b then 1+h/3 else 1) := by
  by_cases hs : net.source e = b <;> by_cases ht : net.requester e = some b
  · exact (net.noLoop e (by simpa [hs] using ht)).elim
  all_goals simp only [outgoingEdges, incomingEdges, Finset.filter_singleton,
    hs, ht, ite_true, ite_false, Finset.card_singleton, Finset.card_empty]
  all_goals norm_num [blockFactor, Nat.descFactorial]

theorem redirectionInclusion_singleton (net : RedirectionIncidence E B)
    (h : ℝ) (e : E) : redirectionInclusion net h {e} = (3+h)/18 := by
  rw [redirectionInclusion_factorization]
  simp_rw [singleton_block_factor]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq, Finset.mem_univ, ite_true]
  cases ht : net.requester e with
  | none => simp [inclusionPrefactor, privateMultiplier, ht]; ring
  | some b => simp [inclusionPrefactor, privateMultiplier, ht]; ring

omit [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] in
theorem inclusionPrefactor_positive (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (A : Finset E) : 0 < inclusionPrefactor net h A := by
  unfold inclusionPrefactor
  apply mul_pos (pow_pos (by norm_num) _)
  apply Finset.prod_pos
  intro e _
  unfold privateMultiplier
  split <;> positivity

omit [Fintype E] [Fintype B] [DecidableEq B] in
theorem inclusionPrefactor_insert (net : RedirectionIncidence E B)
    (h : ℝ) (A : Finset E) (e : E) (he : e ∉ A) :
    inclusionPrefactor net h (insert e A) =
      ((1/2)*privateMultiplier net h e)*inclusionPrefactor net h A := by
  simp [inclusionPrefactor, Finset.card_insert_of_notMem he, Finset.prod_insert he, pow_succ]
  ring

end PoissonReserve.R019
