module

public import PoissonReserve.MarkedRequirementGeometry
public import PoissonReserve.MarkedBirthAvoidance
public import PoissonReserve.BankMixedAvoidance
public import PoissonReserve.BankAvoidanceBounds

/-! Removing the actual completion density from matching trigger/avoidance requirements. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B V : Type*}

def bankRequirementIndicator (ends : E × Bool ↪ V) (F O : Finset E)
    (σ : BankState V) : ℝ :=
  realIndicator (bankMatches ends F σ) *
    ∏ e ∈ O, realIndicator (bankPartner σ (ends (e,false)) ≠ ends (e,true))

theorem bankRequirementIndicator_nonneg (ends : E × Bool ↪ V) (F O : Finset E)
    (σ : BankState V) : 0 ≤ bankRequirementIndicator ends F O σ :=
  mul_nonneg (realIndicator_nonneg _) (Finset.prod_nonneg (fun _ _ => realIndicator_nonneg _))

theorem bankRequirementIndicator_event (ends : E × Bool ↪ V) (F O : Finset E)
    (σ : BankState V) :
    bankRequirementIndicator ends F O σ = realIndicator (bankMatches ends F σ ∧ bankAvoids ends O σ) := by
  rw [bankRequirementIndicator, realIndicator_prod, realIndicator_and]
  rfl

theorem bankRequirementIndicator_relabel [DecidableEq E] (ends : E × Bool ↪ V) (F O : Finset E)
    (g : V ≃ V) (hfix : ∀ e ∈ F ∪ O, ∀ t, g (ends (e,t)) = ends (e,t))
    (σ : BankState V) :
    bankRequirementIndicator ends F O (bankRelabel g σ) = bankRequirementIndicator ends F O σ := by
  classical
  have hm : bankMatches ends F (bankRelabel g σ) ↔ bankMatches ends F σ := by
    apply bankMatches_relabel_fixed
    intro v hv
    obtain ⟨⟨e,t⟩,he,rfl⟩ := Finset.mem_map.mp hv
    exact hfix e (Finset.mem_union_left O (Finset.mem_product.mp he).1) t
  unfold bankRequirementIndicator
  rw [hm]
  congr 1
  apply Finset.prod_congr rfl
  intro e he
  have hf := hfix e (Finset.mem_union_right F he)
  have hp : bankPartner (bankRelabel g σ) (ends (e,false)) = g (bankPartner σ (ends (e,false))) := by
    simpa only [hf false] using bankPartner_relabel g σ (ends (e,false))
  have heq : bankPartner (bankRelabel g σ) (ends (e,false)) = ends (e,true) ↔
      bankPartner σ (ends (e,false)) = ends (e,true) := by
    rw [hp]
    conv_lhs => rhs; rw [← hf true]
    exact g.injective.eq_iff
  change realIndicator (¬ bankPartner (bankRelabel g σ) (ends (e,false)) = ends (e,true)) = _
  rw [heq]

theorem bool_finset_singleton_of_missing (A : Finset Bool) (t : Bool)
    (hA : A ≠ ∅) (ht : t ∉ A) : A = {!t} := by
  obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have hu' : u = !t := by cases u <;> cases t <;> simp_all
  rw [hu'] at hu
  ext v
  simp only [Finset.mem_singleton]
  constructor
  · intro hv
    cases v <;> cases t <;> simp_all
  · intro hv
    simpa only [hv] using hu

variable [DecidableEq E] [DecidableEq B] [Fintype V] [DecidableEq V]

omit [DecidableEq B] [Fintype V] in
theorem bankRequirementIndicator_columnSwap (D : OwnedColumnData B V)
    (ends : E × Bool ↪ V) (F O : Finset E) (key : E → B × Bool) (i : B)
    (hcol : ∀ e ∈ F ∪ O, ends (e,true) = D.column (key e))
    (hrow : ∀ e ∈ F ∪ O, ∀ j t, ends (e,false) ≠ D.column (j,t))
    (hsrc : ∀ e ∈ F ∪ O, (key e).1 ≠ i) (σ : BankState V) :
    bankRequirementIndicator ends F O (bankRelabel (completionColumnSwap D i) σ) =
      bankRequirementIndicator ends F O σ := by
  apply bankRequirementIndicator_relabel
  intro e he t
  cases t
  · exact Equiv.swap_apply_of_ne_of_ne (hrow e he i false) (hrow e he i true)
  · rw [hcol e he]
    exact completionColumnSwap_other D i (key e).1 (Ne.symm (hsrc e he)) (key e).2

omit [DecidableEq B] [Fintype V] in
theorem completionDensity_swap_not_mem (D : OwnedColumnData B V)
    (S : Finset B) (i : B) (hi : i ∉ S) (σ : BankState V) :
    completionDensity D S (bankRelabel (completionColumnSwap D i) σ) = completionDensity D S σ := by
  unfold completionDensity
  apply Finset.prod_congr rfl
  intro j hj
  exact completionKappa_swap_other D i j (fun hij => hi (hij ▸ hj)) σ

omit [Fintype V] [DecidableEq V] in
theorem bankRequirementIndicator_erase (ends : E × Bool ↪ V) (F O : Finset E)
    (e : E) (he : e ∈ O) (σ : BankState V) :
    bankRequirementIndicator ends F O σ = bankRequirementIndicator ends F (O.erase e) σ *
      realIndicator (bankPartner σ (ends (e,false)) ≠ ends (e,true)) := by
  unfold bankRequirementIndicator
  rw [← Finset.mul_prod_erase O _ he]
  ring

theorem marked_bank_requirement_remove (D : OwnedColumnData B V)
    (ends : E × Bool ↪ V) (F O : Finset E) (key : E → B × Bool)
    (hcol : ∀ e ∈ F ∪ O, ends (e,true) = D.column (key e))
    (hrow : ∀ e ∈ F ∪ O, ∀ j t, ends (e,false) ≠ D.column (j,t))
    (htrigger : ∀ e ∈ F, D.occupied (key e).1 = ∅)
    (hordinary : ∀ e ∈ O, (key e).2 ∉ D.occupied (key e).1)
    (hfree : ∀ e ∈ O, ∀ i t, t ∈ D.occupied i → ends (e,false) ≠ D.row i t)
    (S : Finset B) (i : B) (hi : i ∉ S) :
    finiteAverage (fun σ => bankRequirementIndicator ends F O σ * completionKappa D i σ *
      completionDensity D S σ) ≤
    finiteAverage (fun σ => bankRequirementIndicator ends F O σ * completionDensity D S σ) := by
  classical
  by_cases hocc : D.occupied i = ∅
  · simp only [completionKappa_empty D i hocc, mul_one, le_refl]
  have hFsrc : ∀ e ∈ F, (key e).1 ≠ i := by
    intro e he hk
    exact hocc (hk ▸ htrigger e he)
  by_cases hex : ∃ e ∈ O, (key e).1 = i
  · obtain ⟨e,he,hkey⟩ := hex
    have hmiss : (key e).2 ∉ D.occupied i := by simpa only [hkey] using hordinary e he
    have hsingle : D.occupied i = {!(key e).2} :=
      bool_finset_singleton_of_missing _ _ hocc hmiss
    have hOther : ∀ f ∈ O.erase e, (key f).1 ≠ i := by
      intro f hf hfi
      have hfO := (Finset.mem_erase.mp hf).2
      have hfm := hordinary f hfO
      rw [hfi, hsingle, Finset.mem_singleton] at hfm
      have hb : (key f).2 = (key e).2 := by
        cases hfe : (key f).2 <;> cases hee : (key e).2 <;> simp_all
      have hk : key f = key e := Prod.ext (hfi.trans hkey.symm) hb
      have hend : ends (f,true) = ends (e,true) := by
        rw [hcol f (Finset.mem_union_right F hfO), hcol e (Finset.mem_union_right F he), hk]
      exact (Finset.mem_erase.mp hf).1 (congrArg Prod.fst (ends.injective hend))
    let w := fun σ => bankRequirementIndicator ends F (O.erase e) σ * completionDensity D S σ
    have hw : ∀ σ, 0 ≤ w σ := fun σ => mul_nonneg
      (bankRequirementIndicator_nonneg ends F (O.erase e) σ) (completionDensity_nonneg D S σ)
    have hwi : ∀ σ, w (bankRelabel (completionColumnSwap D i) σ) = w σ := by
      intro σ
      dsimp [w]
      rw [completionDensity_swap_not_mem D S i hi σ]
      congr 1
      apply bankRequirementIndicator_columnSwap D ends F (O.erase e) key i
      · intro f hf
        exact hcol f (Finset.mem_union.mp hf |>.elim (Finset.mem_union_left O)
          (fun hh => Finset.mem_union_right F (Finset.mem_of_mem_erase hh)))
      · intro f hf
        exact hrow f (Finset.mem_union.mp hf |>.elim (Finset.mem_union_left O)
          (fun hh => Finset.mem_union_right F (Finset.mem_of_mem_erase hh)))
      · intro f hf
        exact (Finset.mem_union.mp hf).elim (hFsrc f) (hOther f)
    have hret : (!(key e).2) ∈ D.occupied i := by simp [hsingle]
    have hbcol : D.column (i, !(!(key e).2)) = ends (e,true) := by
      rw [Bool.not_not, ← hkey]
      exact (hcol e (Finset.mem_union_right F he)).symm
    have hdom := marked_single_birth_avoidance_domination D i (!(key e).2) hsingle
      (ends (e,false)) (hfree e he i _ hret)
      (hrow e (Finset.mem_union_right F he) i false)
      (hrow e (Finset.mem_union_right F he) i true) w hw hwi
    simp only [hbcol] at hdom
    calc
      _ = finiteAverage (fun σ => w σ * completionKappa D i σ *
          realIndicator (bankPartner σ (ends (e,false)) ≠ ends (e,true))) := by
        apply finiteAverage_congr
        intro σ
        rw [bankRequirementIndicator_erase ends F O e he σ]
        dsimp [w]
        ring
      _ ≤ finiteAverage (fun σ => w σ *
          realIndicator (bankPartner σ (ends (e,false)) ≠ ends (e,true))) := hdom
      _ = _ := by
        apply finiteAverage_congr
        intro σ
        rw [bankRequirementIndicator_erase ends F O e he σ]
        dsimp [w]
        ring
  · have hOsrc : ∀ e ∈ O, (key e).1 ≠ i := by
      intro e he hk
      exact hex ⟨e,he,hk⟩
    let w := fun σ => bankRequirementIndicator ends F O σ * completionDensity D S σ
    have hwi : ∀ σ, w (bankRelabel (completionColumnSwap D i) σ) = w σ := by
      intro σ
      dsimp [w]
      rw [completionDensity_swap_not_mem D S i hi σ]
      congr 1
      exact bankRequirementIndicator_columnSwap D ends F O key i hcol hrow
        (fun e he => (Finset.mem_union.mp he).elim (hFsrc e) (hOsrc e)) σ
    have hc := finiteAverage_cancel_pair (bankRelabel (completionColumnSwap D i))
      w (completionKappa D i) hwi (completionKappa_swap_sum D i)
    apply le_of_eq
    calc
      _ = finiteAverage (fun σ => w σ * completionKappa D i σ) := by
        apply finiteAverage_congr
        intro σ
        dsimp [w]
        ring
      _ = _ := hc

theorem marked_bank_requirement_density_domination (D : OwnedColumnData B V)
    (ends : E × Bool ↪ V) (F O : Finset E) (key : E → B × Bool)
    (hcol : ∀ e ∈ F ∪ O, ends (e,true) = D.column (key e))
    (hrow : ∀ e ∈ F ∪ O, ∀ j t, ends (e,false) ≠ D.column (j,t))
    (htrigger : ∀ e ∈ F, D.occupied (key e).1 = ∅)
    (hordinary : ∀ e ∈ O, (key e).2 ∉ D.occupied (key e).1)
    (hfree : ∀ e ∈ O, ∀ i t, t ∈ D.occupied i → ends (e,false) ≠ D.row i t)
    (S : Finset B) :
    finiteAverage (fun σ => bankRequirementIndicator ends F O σ * completionDensity D S σ) ≤
      finiteAverage (bankRequirementIndicator ends F O) := by
  induction S using Finset.induction_on with
  | empty => simp [completionDensity]
  | @insert i S hi ih =>
      have hrem := marked_bank_requirement_remove D ends F O key hcol hrow htrigger hordinary hfree S i hi
      have heq : finiteAverage (fun σ => bankRequirementIndicator ends F O σ *
          completionDensity D (insert i S) σ) =
          finiteAverage (fun σ => bankRequirementIndicator ends F O σ * completionKappa D i σ *
            completionDensity D S σ) := by
        apply finiteAverage_congr
        intro σ
        simp only [completionDensity, Finset.prod_insert hi]
        ring
      rw [heq]
      exact hrem.trans ih

theorem marked_bank_requirement_mass_domination [Fintype B]
    (D : OwnedColumnData B V) (ends : E × Bool ↪ V) (F O : Finset E) (key : E → B × Bool)
    (hcol : ∀ e ∈ F ∪ O, ends (e,true) = D.column (key e))
    (hrow : ∀ e ∈ F ∪ O, ∀ j t, ends (e,false) ≠ D.column (j,t))
    (htrigger : ∀ e ∈ F, D.occupied (key e).1 = ∅)
    (hordinary : ∀ e ∈ O, (key e).2 ∉ D.occupied (key e).1)
    (hfree : ∀ e ∈ O, ∀ i t, t ∈ D.occupied i → ends (e,false) ≠ D.row i t) :
    markedBankEventMass D Finset.univ (fun σ => bankMatches ends F σ ∧ bankAvoids ends O σ) ≤
      bankMass (fun σ => bankMatches ends F σ ∧ bankAvoids ends O σ) := by
  rw [markedBankEventMass_average, ← finiteAverage_indicator_bank]
  have hf : bankRequirementIndicator ends F O =
      fun σ => realIndicator (bankMatches ends F σ ∧ bankAvoids ends O σ) :=
    funext (bankRequirementIndicator_event ends F O)
  have h := marked_bank_requirement_density_domination D ends F O key hcol hrow htrigger hordinary hfree Finset.univ
  simpa only [hf] using h

end PoissonReserve.R019
