module

public import PoissonReserve.MarkedBankInclusions

/-! Exact one-edge marginals of the concrete completion-biased matching bank. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {B V : Type*} [Fintype V] [DecidableEq V]
  [Nonempty (BankState V)]

def singleBankEndpoints (a b : V) (hab : a ≠ b) : Unit × Bool ↪ V where
  toFun x := if x.2 then b else a
  inj' := by
    rintro ⟨u, t⟩ ⟨v, c⟩ h
    cases u; cases v; cases t <;> cases c <;> simp_all

theorem concrete_uniformBank_hit (a b : V) (hab : a ≠ b) :
    bankMass (fun σ => bankPartner σ a = b) =
      1 / ((Fintype.card V : ℝ) - 1) := by
  let ends := singleBankEndpoints a b hab
  have h := concrete_uniformBank_inclusions ends (Finset.univ : Finset Unit)
  have he : bankMass (fun σ => bankPartner σ a = b) =
      bankMass (bankMatches ends Finset.univ) := by
    apply bankMass_congr
    intro σ
    simp only [bankMatches, Finset.mem_univ, forall_true_left]
    change bankPartner σ a = b ↔ ∀ _ : Unit, bankPartner σ a = b
    simp
  rw [he, h]
  norm_num [bankDenominator]

omit [DecidableEq V] [Nonempty (BankState V)] in
theorem finiteAverage_realIndicator_eq_bankMass (A : BankState V → Prop) :
    finiteAverage (fun σ => realIndicator (A σ)) = bankMass A := by
  classical
  unfold finiteAverage bankMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : A σ <;> simp [h, realIndicator, uniformBankWeight]

variable [Fintype B] [DecidableEq B]

omit [Nonempty (BankState V)] in
theorem markedBank_hit_average (D : OwnedColumnData B V)
    (i : B) (t : Bool) (a : V)
    (ha : ∀ j c, a ≠ D.column (j, c)) :
    markedBankEventMass D Finset.univ (fun σ => bankPartner σ a = D.column (i, t)) =
      finiteAverage (fun σ => realIndicator (bankPartner σ a = D.column (i, t)) *
        completionKappa D i σ) := by
  classical
  have hIJ : Disjoint (Finset.univ.erase i) ({i} : Finset B) := by simp
  have hU : (Finset.univ.erase i) ∪ ({i} : Finset B) = Finset.univ := by
    ext j
    simp
  have hw : ∀ j ∈ Finset.univ.erase i, ∀ σ : BankState V,
      realIndicator (bankPartner (bankRelabel (completionColumnSwap D j) σ) a =
        D.column (i, t)) = realIndicator (bankPartner σ a = D.column (i, t)) := by
    intro j hj σ
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hja : completionColumnSwap D j a = a :=
      Equiv.swap_apply_of_ne_of_ne (ha j false) (ha j true)
    have hp : bankPartner (bankRelabel (completionColumnSwap D j) σ) a =
        completionColumnSwap D j (bankPartner σ a) := by
      simpa only [hja] using bankPartner_relabel (completionColumnSwap D j) σ a
    have he : bankPartner (bankRelabel (completionColumnSwap D j) σ) a = D.column (i, t) ↔
        bankPartner σ a = D.column (i, t) := by
      rw [hp]
      conv_lhs => rhs; rw [← completionColumnSwap_other D j i hji t]
      exact (completionColumnSwap D j).injective.eq_iff
    simp only [he]
  rw [markedBankEventMass_average, ← hU,
    completionDensity_cancel_disjoint D _ _ hIJ _ hw]
  simp only [completionDensity, Finset.prod_singleton]

theorem markedBank_hit_empty (D : OwnedColumnData B V)
    (i : B) (t : Bool) (a : V) (hocc : D.occupied i = ∅)
    (ha : ∀ j c, a ≠ D.column (j, c)) :
    markedBankEventMass D Finset.univ (fun σ => bankPartner σ a = D.column (i, t)) =
      1 / ((Fintype.card V : ℝ) - 1) := by
  rw [markedBank_hit_average D i t a ha]
  have he : (fun σ => realIndicator (bankPartner σ a = D.column (i, t)) *
      completionKappa D i σ) =
      (fun σ => realIndicator (bankPartner σ a = D.column (i, t))) := by
    funext σ
    rw [completionKappa_empty D i hocc σ, mul_one]
  rw [he, finiteAverage_realIndicator_eq_bankMass, concrete_uniformBank_hit a _ (ha i t)]

def birthReturnEndpoints (D : OwnedColumnData B V) (i : B) (t : Bool)
    (a : V) (hat : t ∈ D.occupied i) (har : a ≠ D.row i t)
    (ha : ∀ j c, a ≠ D.column (j, c)) : Bool × Bool ↪ V where
  toFun x := if x.1 then (if x.2 then D.column (i, t) else D.row i t)
    else (if x.2 then D.column (i, !t) else a)
  inj' := by
    have hrc : D.row i t ≠ D.column (i, t) := D.row_column_ne i t hat i t
    have hrn : D.row i t ≠ D.column (i, !t) := D.row_column_ne i t hat i (!t)
    have hcc : D.column (i, t) ≠ D.column (i, !t) := by
      intro h
      have hc := congrArg Prod.snd (D.column.injective h)
      cases t <;> cases hc
    have hac := ha i t
    have han := ha i (!t)
    rintro ⟨e, c⟩ ⟨f, b⟩ h
    cases e <;> cases c <;> cases f <;> cases b <;> simp_all

theorem markedBank_hit_singleton (D : OwnedColumnData B V)
    (i : B) (t : Bool) (a : V) (hocc : D.occupied i = {t})
    (har : a ≠ D.row i t) (ha : ∀ j c, a ≠ D.column (j, c)) :
    markedBankEventMass D Finset.univ (fun σ => bankPartner σ a = D.column (i, !t)) =
      1 / ((Fintype.card V : ℝ) - 1) +
      1 / (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 3)) := by
  classical
  have hat : t ∈ D.occupied i := by simp [hocc]
  let ends := birthReturnEndpoints D i t a hat har ha
  have hfix : ∀ j ∈ Finset.univ.erase i,
      ∀ v ∈ bankEndpointSet ends ({false} : Finset Bool), completionColumnSwap D j v = v := by
    intro j hj v hv
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    obtain ⟨⟨e, c⟩, hec, rfl⟩ := Finset.mem_map.mp hv
    have he : e = false := by simpa using (Finset.mem_product.mp hec).1
    subst e
    cases c
    · exact Equiv.swap_apply_of_ne_of_ne (ha j false) (ha j true)
    · exact completionColumnSwap_other D j i hji (!t)
  have h := concrete_markedBank_birth_inclusions D ends (Finset.univ.erase i) {i}
    {false} (fun _ => true) (fun _ => false) (fun _ => t)
    (by simp) (by intro x hx y hy _; exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)
    (by simp) hfix (by intro j hj; simpa using (Finset.mem_singleton.mp hj) ▸ hocc)
    (by intro j hj; have he := Finset.mem_singleton.mp hj; subst j; rfl)
    (by intro j hj; have he := Finset.mem_singleton.mp hj; subst j; rfl)
    (by simp)
    (by intro j hj; have he := Finset.mem_singleton.mp hj; subst j; rfl)
  have hU : (Finset.univ.erase i) ∪ ({i} : Finset B) = Finset.univ := by
    ext j
    simp
  rw [hU] at h
  have hevent : bankMatches ends ({false} : Finset Bool) =
      (fun σ => bankPartner σ a = D.column (i, !t)) := by
    funext σ
    apply propext
    simp only [bankMatches, Finset.mem_singleton, forall_eq]
    rfl
  rw [hevent] at h
  norm_num [bankDenominator, Finset.sum_range_succ, Finset.prod_range_succ, sub_sub] at h
  simpa only [one_div, mul_inv_rev] using h

end PoissonReserve.R019
