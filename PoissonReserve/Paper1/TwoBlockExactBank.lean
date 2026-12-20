module

public import PoissonReserve.MarkedRequirementBank

@[expose] public section

/-!
# The exact marked bank identity (refined mixed bank formula)

`marked_bank_requirement_density_domination` removes the completion density from a
trigger/avoidance requirement with an inequality.  Here the same removal is done with an
equality.  If the block `i` of an ordinary requirement `g` owns one row `y` (pinned to the
column `(i,t)`), then on `{g ∈ T}` the density is `κ_i = 1 + 1{y ∼ (i,t)}` exactly, and
pairing gives `E[w κ_i 1{g ∉ T}] = E[w 1{g ∉ T}] - E[w 1{g ∈ T} 1{y ∼ (i,t)}]`.
Iterating over the blocks gives the exact value

  `Σ_{U ⊆ O_b} (-1)^|U| π_{|F|+2|U|}(d) A_{|O|-|U|}(d - 2(|F|+2|U|))`,

i.e. `π_r(d) A_{k,b}(d-2r)` with the factor `(1 - z - z²)` for each ordinary requirement in an
occupied block.
-/

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

set_option linter.unusedSectionVars false

theorem finiteAverage_sub' {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    finiteAverage (fun ω => f ω - g ω) = finiteAverage f - finiteAverage g := by
  simp only [finiteAverage, Finset.sum_sub_distrib, mul_sub]

section Step

variable {B V : Type*} [Fintype V] [DecidableEq V] (D : OwnedColumnData B V)

/-- One ordinary requirement in an occupied block: the exact removal of `κ_i`. -/
theorem single_birth_exact (i : B) (t : Bool) (ht : D.occupied i = {t}) (a : V)
    (ha : a ≠ D.row i t) (w : BankState V → ℝ)
    (hinv : ∀ σ, w (bankRelabel (completionColumnSwap D i) σ) = w σ) :
    finiteAverage (fun σ => w σ * completionKappa D i σ *
      realIndicator (bankPartner σ a ≠ D.column (i, !t))) =
    finiteAverage (fun σ => w σ * realIndicator (bankPartner σ a ≠ D.column (i, !t))) -
    finiteAverage (fun σ => w σ * (realIndicator (bankPartner σ a = D.column (i, !t)) *
      realIndicator (bankPartner σ (D.row i t) = D.column (i, t)))) := by
  classical
  have hpt : ∀ σ, w σ * completionKappa D i σ *
      realIndicator (bankPartner σ a ≠ D.column (i, !t)) =
      w σ * completionKappa D i σ - (w σ * realIndicator (bankPartner σ a = D.column (i, !t)) +
        w σ * (realIndicator (bankPartner σ a = D.column (i, !t)) *
          realIndicator (bankPartner σ (D.row i t) = D.column (i, t)))) := by
    intro σ
    by_cases hb : bankPartner σ a = D.column (i, !t)
    · rw [completionKappa_singleton_on_birth D i t ht σ a ha hb]
      simp only [realIndicator, hb, ne_eq, not_true_eq_false, ite_false, ite_true]
      ring_nf
    · simp only [realIndicator, hb, ne_eq, not_false_eq_true, ite_false, ite_true]
      ring
  have hk : finiteAverage (fun σ => w σ * completionKappa D i σ) = finiteAverage w :=
    finiteAverage_cancel_pair (bankRelabel (completionColumnSwap D i)) w (completionKappa D i)
      hinv (completionKappa_swap_sum D i)
  have hn : ∀ σ, w σ * realIndicator (bankPartner σ a ≠ D.column (i, !t)) =
      w σ - w σ * realIndicator (bankPartner σ a = D.column (i, !t)) := by
    intro σ
    rw [show (bankPartner σ a ≠ D.column (i, !t)) = ¬ (bankPartner σ a = D.column (i, !t)) from rfl,
      realIndicator_not]
    ring
  rw [finiteAverage_congr hpt, finiteAverage_sub', finiteAverage_add, hk,
    finiteAverage_congr hn, finiteAverage_sub']
  ring

end Step

section Multi

variable {E B V : Type*} [DecidableEq E] [DecidableEq B] [Fintype V] [DecidableEq V]
  (D : OwnedColumnData B V) (ends : E × Bool ↪ V) (key : E → B × Bool)

/-- The pinned pair of the block of `e`: its owned row and the column it holds. -/
def pinInd (σ : BankState V) (e : E) : ℝ :=
  realIndicator (bankPartner σ (D.row (key e).1 (!(key e).2)) = D.column ((key e).1, !(key e).2))

def matchInd (σ : BankState V) (e : E) : ℝ :=
  realIndicator (bankPartner σ (ends (e, false)) = ends (e, true))

/-- Requirements `F` matched, `O \ U` avoided, and each `e ∈ U` matched together with its pin. -/
def gInd (F O U : Finset E) (σ : BankState V) : ℝ :=
  bankRequirementIndicator ends F (O \ U) σ * ∏ e ∈ U, (matchInd ends σ e * pinInd D key σ e)

/-- Ordinary requirements whose block is occupied. -/
def occOrd (O : Finset E) : Finset E := O.filter (fun e => D.occupied (key e).1 ≠ ∅)

structure ExactBankHyp (F O : Finset E) : Prop where
  hcol : ∀ e ∈ F ∪ O, ends (e, true) = D.column (key e)
  hrow : ∀ e ∈ F ∪ O, ∀ j t, ends (e, false) ≠ D.column (j, t)
  htrigger : ∀ e ∈ F, D.occupied (key e).1 = ∅
  hordinary : ∀ e ∈ O, (key e).2 ∉ D.occupied (key e).1
  hfree : ∀ e ∈ O, ∀ i t, t ∈ D.occupied i → ends (e, false) ≠ D.row i t
  hFO : Disjoint F O

variable {D ends key}

omit [Fintype V] [DecidableEq V] in
theorem ExactBankHyp.occ_single {F O : Finset E} (H : ExactBankHyp D ends key F O)
    (e : E) (he : e ∈ O) (hne : D.occupied (key e).1 ≠ ∅) :
    D.occupied (key e).1 = {!(key e).2} :=
  bool_finset_singleton_of_missing _ _ hne (H.hordinary e he)

omit [Fintype V] [DecidableEq V] in
theorem ExactBankHyp.unique {F O : Finset E} (H : ExactBankHyp D ends key F O)
    (e f : E) (he : e ∈ O) (hf : f ∈ O) (hk : (key f).1 = (key e).1)
    (hne : D.occupied (key e).1 ≠ ∅) : f = e := by
  have hsingle := H.occ_single e he hne
  have hfm := H.hordinary f hf
  rw [hk, hsingle, Finset.mem_singleton] at hfm
  have hb : (key f).2 = (key e).2 := by
    cases hfe : (key f).2 <;> cases hee : (key e).2 <;> simp_all
  have hkk : key f = key e := Prod.ext hk hb
  have hend : ends (f, true) = ends (e, true) := by
    rw [H.hcol f (Finset.mem_union_right F hf), H.hcol e (Finset.mem_union_right F he), hkk]
  exact congrArg Prod.fst (ends.injective hend)

omit [DecidableEq E] [DecidableEq B] in
theorem matchInd_swap (i : B) (e : E) (hcol : ends (e, true) = D.column (key e))
    (hrow : ∀ j t, ends (e, false) ≠ D.column (j, t)) (hi : (key e).1 ≠ i) (σ : BankState V) :
    matchInd ends (bankRelabel (completionColumnSwap D i) σ) e = matchInd ends σ e := by
  classical
  have hga : completionColumnSwap D i (ends (e, false)) = ends (e, false) :=
    Equiv.swap_apply_of_ne_of_ne (hrow i false) (hrow i true)
  have hgb : completionColumnSwap D i (ends (e, true)) = ends (e, true) := by
    rw [hcol]; exact completionColumnSwap_other D i (key e).1 (Ne.symm hi) (key e).2
  have hp : bankPartner (bankRelabel (completionColumnSwap D i) σ) (ends (e, false)) =
      completionColumnSwap D i (bankPartner σ (ends (e, false))) := by
    simpa only [hga] using bankPartner_relabel (completionColumnSwap D i) σ (ends (e, false))
  unfold matchInd
  rw [hp]
  conv_lhs => rw [← hgb]
  rw [(completionColumnSwap D i).injective.eq_iff]

omit [DecidableEq E] [DecidableEq B] in
theorem pinInd_swap (i : B) (e : E) (hocc : (!(key e).2) ∈ D.occupied (key e).1)
    (hi : (key e).1 ≠ i) (σ : BankState V) :
    pinInd D key (bankRelabel (completionColumnSwap D i) σ) e = pinInd D key σ e := by
  classical
  unfold pinInd
  rw [completionPartner_swap_other D i (key e).1 (Ne.symm hi) σ _ _ hocc]


theorem gInd_insert (F O U : Finset E) (g : E) (hgO : g ∈ O) (hgU : g ∉ U) (σ : BankState V) :
    gInd D ends key F O (insert g U) σ =
      (bankRequirementIndicator ends F ((O \ U).erase g) σ *
        ∏ e ∈ U, (matchInd ends σ e * pinInd D key σ e)) *
        (matchInd ends σ g * pinInd D key σ g) := by
  classical
  unfold gInd
  have hs : O \ insert g U = (O \ U).erase g := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [hs, Finset.prod_insert hgU]
  ring

theorem gInd_split (F O U : Finset E) (g : E) (hgO : g ∈ O) (hgU : g ∉ U) (σ : BankState V) :
    gInd D ends key F O U σ =
      (bankRequirementIndicator ends F ((O \ U).erase g) σ *
        ∏ e ∈ U, (matchInd ends σ e * pinInd D key σ e)) *
        realIndicator (bankPartner σ (ends (g, false)) ≠ ends (g, true)) := by
  classical
  unfold gInd
  rw [bankRequirementIndicator_erase ends F (O \ U) g (Finset.mem_sdiff.mpr ⟨hgO, hgU⟩) σ]
  ring

/-- Removing all completion factors: the exact expansion over occupied ordinary requirements. -/
theorem gInd_density {F O : Finset E} (H : ExactBankHyp D ends key F O) (S : Finset B) :
    ∀ U, U ⊆ occOrd D key O → (∀ e ∈ U, (key e).1 ∉ S) →
      finiteAverage (fun σ => gInd D ends key F O U σ * completionDensity D S σ) =
        ∑ U' ∈ ((occOrd D key O).filter (fun e => (key e).1 ∈ S)).powerset,
          (-1 : ℝ) ^ U'.card * finiteAverage (gInd D ends key F O (U ∪ U')) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro U _ _
      simp [completionDensity]
  | @insert i S hi ih =>
      intro U hUO hUS
      have hUS' : ∀ e ∈ U, (key e).1 ∉ S := fun e he h => hUS e he (Finset.mem_insert_of_mem h)
      have hUi : ∀ e ∈ U, (key e).1 ≠ i := fun e he h => hUS e he (h ▸ Finset.mem_insert_self _ _)
      have hUocc : ∀ e ∈ U, (!(key e).2) ∈ D.occupied (key e).1 := by
        intro e he
        have he' := Finset.mem_filter.mp (hUO he)
        rw [H.occ_single e he'.1 he'.2]; simp
      have hUmem : ∀ e ∈ U, e ∈ O := fun e he => (Finset.mem_filter.mp (hUO he)).1
      have hden : ∀ σ, gInd D ends key F O U σ * completionDensity D (insert i S) σ =
          gInd D ends key F O U σ * completionDensity D S σ * completionKappa D i σ := by
        intro σ; simp only [completionDensity, Finset.prod_insert hi]; ring
      rw [finiteAverage_congr hden]
      -- invariance of the U-part
      have hUinv : ∀ σ, (∏ e ∈ U, (matchInd ends (bankRelabel (completionColumnSwap D i) σ) e *
          pinInd D key (bankRelabel (completionColumnSwap D i) σ) e)) =
          ∏ e ∈ U, (matchInd ends σ e * pinInd D key σ e) := by
        intro σ
        apply Finset.prod_congr rfl
        intro e he
        have hO := hUmem e he
        rw [matchInd_swap i e (H.hcol e (Finset.mem_union_right F hO))
          (H.hrow e (Finset.mem_union_right F hO)) (hUi e he) σ,
          pinInd_swap i e (hUocc e he) (hUi e he) σ]
      by_cases hex : ∃ g ∈ O, (key g).1 = i ∧ D.occupied i ≠ ∅
      · obtain ⟨g, hgO, hgi, hne⟩ := hex
        have hne' : D.occupied (key g).1 ≠ ∅ := by rw [hgi]; exact hne
        have hsingle : D.occupied i = {!(key g).2} := by rw [← hgi]; exact H.occ_single g hgO hne'
        have hgU : g ∉ U := fun h => hUi g h hgi
        have hgOb : g ∈ occOrd D key O := Finset.mem_filter.mpr ⟨hgO, hne'⟩
        -- the weight without the requirement of g
        let w : BankState V → ℝ := fun σ =>
          (bankRequirementIndicator ends F ((O \ U).erase g) σ *
            ∏ e ∈ U, (matchInd ends σ e * pinInd D key σ e)) * completionDensity D S σ
        have hwinv : ∀ σ, w (bankRelabel (completionColumnSwap D i) σ) = w σ := by
          intro σ
          dsimp only [w]
          rw [completionDensity_swap_not_mem D S i hi σ, hUinv σ]
          congr 2
          apply bankRequirementIndicator_columnSwap D ends F ((O \ U).erase g) key i
          · intro f hf
            rcases Finset.mem_union.mp hf with hf | hf
            · exact H.hcol f (Finset.mem_union_left O hf)
            · exact H.hcol f (Finset.mem_union_right F
                (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hf)).1)
          · intro f hf
            rcases Finset.mem_union.mp hf with hf | hf
            · exact H.hrow f (Finset.mem_union_left O hf)
            · exact H.hrow f (Finset.mem_union_right F
                (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hf)).1)
          · intro f hf hfi
            rcases Finset.mem_union.mp hf with hf | hf
            · exact hne (hfi ▸ H.htrigger f hf)
            · have hfO := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hf)).1
              have := H.unique g f hgO hfO (hfi.trans hgi.symm) hne'
              exact (Finset.mem_erase.mp hf).1 this
        have hcolg : D.column (i, !(!(key g).2)) = ends (g, true) := by
          rw [Bool.not_not, ← hgi]; exact (H.hcol g (Finset.mem_union_right F hgO)).symm
        have hfreeg : ends (g, false) ≠ D.row i (!(key g).2) :=
          H.hfree g hgO i _ (by rw [hsingle]; simp)
        have hstep := single_birth_exact D i (!(key g).2) hsingle (ends (g, false)) hfreeg w hwinv
        rw [hcolg] at hstep
        have e1 : ∀ σ, gInd D ends key F O U σ * completionDensity D S σ * completionKappa D i σ =
            w σ * completionKappa D i σ *
              realIndicator (bankPartner σ (ends (g, false)) ≠ ends (g, true)) := by
          intro σ; rw [gInd_split F O U g hgO hgU σ]; ring
        have e2 : ∀ σ, w σ * realIndicator (bankPartner σ (ends (g, false)) ≠ ends (g, true)) =
            gInd D ends key F O U σ * completionDensity D S σ := by
          intro σ; rw [gInd_split F O U g hgO hgU σ]; ring
        have e3 : ∀ σ, w σ * (realIndicator (bankPartner σ (ends (g, false)) = ends (g, true)) *
            realIndicator (bankPartner σ (D.row i (!(key g).2)) = D.column (i, !(key g).2))) =
            gInd D ends key F O (insert g U) σ * completionDensity D S σ := by
          intro σ
          rw [gInd_insert F O U g hgO hgU σ]
          dsimp only [w]
          simp only [matchInd, pinInd, hgi]
          ring
        rw [finiteAverage_congr e1, hstep, finiteAverage_congr e2, finiteAverage_congr e3,
          ih U hUO hUS', ih (insert g U) (Finset.insert_subset hgOb hUO)
            (by
              intro e he
              rcases Finset.mem_insert.mp he with rfl | he
              · rw [hgi]; exact hi
              · exact hUS' e he)]
        have hfilt : (occOrd D key O).filter (fun e => (key e).1 ∈ insert i S) =
            insert g ((occOrd D key O).filter (fun e => (key e).1 ∈ S)) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨he, h | h⟩
            · left
              have heO := (Finset.mem_filter.mp he).1
              exact H.unique g e hgO heO (h.trans hgi.symm) hne'
            · exact Or.inr ⟨he, h⟩
          · rintro (rfl | ⟨he, h⟩)
            · exact ⟨hgOb, Or.inl hgi⟩
            · exact ⟨he, Or.inr h⟩
        have hgnot : g ∉ (occOrd D key O).filter (fun e => (key e).1 ∈ S) := by
          intro h; exact hi (hgi ▸ (Finset.mem_filter.mp h).2)
        rw [hfilt, Finset.sum_powerset_insert hgnot, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro U' hU'
        have hgU' : g ∉ U' := fun h => hgnot (Finset.mem_powerset.mp hU' h)
        rw [Finset.card_insert_of_notMem hgU', pow_succ]
        have hun : U ∪ insert g U' = insert g U ∪ U' := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [hun]
        ring
      · push Not at hex
        have hk : finiteAverage (fun σ => gInd D ends key F O U σ * completionDensity D S σ *
            completionKappa D i σ) =
            finiteAverage (fun σ => gInd D ends key F O U σ * completionDensity D S σ) := by
          by_cases hocc : D.occupied i = ∅
          · simp only [completionKappa_empty D i hocc, mul_one]
          · apply finiteAverage_cancel_pair (bankRelabel (completionColumnSwap D i)) _
              (completionKappa D i) _ (completionKappa_swap_sum D i)
            intro σ
            unfold gInd
            rw [completionDensity_swap_not_mem D S i hi σ, hUinv σ]
            congr 2
            apply bankRequirementIndicator_columnSwap D ends F (O \ U) key i
            · intro f hf
              rcases Finset.mem_union.mp hf with hf | hf
              · exact H.hcol f (Finset.mem_union_left O hf)
              · exact H.hcol f (Finset.mem_union_right F (Finset.mem_sdiff.mp hf).1)
            · intro f hf
              rcases Finset.mem_union.mp hf with hf | hf
              · exact H.hrow f (Finset.mem_union_left O hf)
              · exact H.hrow f (Finset.mem_union_right F (Finset.mem_sdiff.mp hf).1)
            · intro f hf hfi
              rcases Finset.mem_union.mp hf with hf | hf
              · exact hocc (hfi ▸ H.htrigger f hf)
              · exact hocc (hex f (Finset.mem_sdiff.mp hf).1 hfi)
        rw [hk, ih U hUO hUS']
        have hfilt : (occOrd D key O).filter (fun e => (key e).1 ∈ insert i S) =
            (occOrd D key O).filter (fun e => (key e).1 ∈ S) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨he, h | h⟩
            · have he' := Finset.mem_filter.mp he
              exact (he'.2 (by rw [h]; exact hex e he'.1 h)).elim
            · exact ⟨he, h⟩
          · rintro ⟨he, h⟩
            exact ⟨he, Or.inr h⟩
        rw [hfilt]


end Multi

section Eval

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty (BankState V)]

/-- Uniform bank: matching `M` and avoiding `A`, for vertex-disjoint pairs given by two maps. -/
theorem mixed_eval {I : Type*} [DecidableEq I] (left right : I → V) (M A : Finset I)
    (hMA : Disjoint M A)
    (hinj : ∀ x ∈ M ∪ A, ∀ y ∈ M ∪ A, ∀ s s' : Bool,
      (if s then right x else left x) = (if s' then right y else left y) → x = y ∧ s = s') :
    finiteAverage (fun σ => (∏ x ∈ M, realIndicator (bankPartner σ (left x) = right x)) *
      ∏ x ∈ A, realIndicator (bankPartner σ (left x) ≠ right x)) =
      bankQ ((Fintype.card V : ℝ) - 1) M.card *
        bankAvoidance ((Fintype.card V : ℝ) - 1 - 2 * (M.card : ℝ)) A.card := by
  classical
  let J := {x // x ∈ M ∪ A}
  let f : J × Bool → V := fun p => if p.2 then right p.1.val else left p.1.val
  have hf : Function.Injective f := by
    rintro ⟨x, s⟩ ⟨y, s'⟩ h
    obtain ⟨h1, h2⟩ := hinj x.1 x.2 y.1 y.2 s s' h
    exact Prod.ext (Subtype.ext h1) h2
  let ends : J × Bool ↪ V := ⟨f, hf⟩
  let F' : Finset J := Finset.univ.filter (fun x => x.val ∈ M)
  let D' : Finset J := Finset.univ.filter (fun x => x.val ∈ A)
  have hdis : Disjoint F' D' := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact Finset.disjoint_left.mp hMA h1 h2
  have hcard : ∀ P : Finset I, P ⊆ M ∪ A →
      (Finset.univ.filter (fun x : J => x.val ∈ P)).card = P.card := by
    intro P hP
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ h; exact Subtype.ext h
    · intro y hy
      exact ⟨⟨y, hP hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have h := concrete_bank_mixed_avoidance ends F' D' hdis
  rw [hcard M Finset.subset_union_left, hcard A Finset.subset_union_right] at h
  rw [← h, ← finiteAverage_indicator_bank]
  apply finiteAverage_congr
  intro σ
  rw [← realIndicator_and, realIndicator_prod, realIndicator_prod]
  congr 2
  · apply propext
    constructor
    · intro hx x hx'
      exact hx x.val (Finset.mem_filter.mp hx').2
    · intro hx x hxM
      exact hx ⟨x, Finset.mem_union_left A hxM⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxM⟩)
  · apply propext
    constructor
    · intro hx x hx'
      exact hx x.val (Finset.mem_filter.mp hx').2
    · intro hx x hxA
      exact hx ⟨x, Finset.mem_union_right M hxA⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩)


end Eval

section Final

variable {E B V : Type*} [DecidableEq E] [DecidableEq B] [Fintype V] [DecidableEq V]
  [Nonempty (BankState V)] {D : OwnedColumnData B V} {ends : E × Bool ↪ V} {key : E → B × Bool}

/-- The two extra disjointness facts needed for the pinned pairs. -/
structure PinHyp (D : OwnedColumnData B V) (ends : E × Bool ↪ V) (F : Finset E) : Prop where
  htf : ∀ e ∈ F, ∀ i t, t ∈ D.occupied i → ends (e, false) ≠ D.row i t
  hown : ∀ i j t s, t ∈ D.occupied i → s ∈ D.occupied j → D.row i t = D.row j s → i = j

def pinLeft (D : OwnedColumnData B V) (ends : E × Bool ↪ V) (key : E → B × Bool) : E ⊕ E → V
  | Sum.inl e => ends (e, false)
  | Sum.inr e => D.row (key e).1 (!(key e).2)

def pinRight (D : OwnedColumnData B V) (ends : E × Bool ↪ V) (key : E → B × Bool) : E ⊕ E → V
  | Sum.inl e => ends (e, true)
  | Sum.inr e => D.column ((key e).1, !(key e).2)

theorem gInd_eval {F O : Finset E} (H : ExactBankHyp D ends key F O) (P : PinHyp D ends F)
    (U : Finset E) (hU : U ⊆ occOrd D key O) :
    finiteAverage (gInd D ends key F O U) =
      bankQ ((Fintype.card V : ℝ) - 1) (F.card + 2 * U.card) *
        bankAvoidance ((Fintype.card V : ℝ) - 1 - 2 * ((F.card + 2 * U.card : ℕ) : ℝ))
          (O.card - U.card) := by
  classical
  have hUO : U ⊆ O := fun e he => (Finset.mem_filter.mp (hU he)).1
  have hUocc : ∀ e ∈ U, D.occupied (key e).1 = {!(key e).2} := fun e he =>
    H.occ_single e (hUO he) (Finset.mem_filter.mp (hU he)).2
  have hFU : Disjoint F U := H.hFO.mono_right hUO
  let M : Finset (E ⊕ E) := (F ∪ U).map Function.Embedding.inl ∪ U.map Function.Embedding.inr
  let A : Finset (E ⊕ E) := (O \ U).map Function.Embedding.inl
  have hMr : Disjoint ((F ∪ U).map Function.Embedding.inl) (U.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hy
    cases hb
  have hMA : Disjoint M A := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hx
      have hab : b = a := Sum.inl_injective hba
      subst hab
      rcases Finset.mem_union.mp hb with hb | hb
      · exact Finset.disjoint_left.mp H.hFO hb (Finset.mem_sdiff.mp ha).1
      · exact (Finset.mem_sdiff.mp ha).2 hb
    · obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx
      cases hb
  have hcardM : M.card = F.card + 2 * U.card := by
    rw [Finset.card_union_of_disjoint hMr, Finset.card_map, Finset.card_map,
      Finset.card_union_of_disjoint hFU]
    ring
  have hcardA : A.card = O.card - U.card := by
    rw [Finset.card_map, Finset.card_sdiff_of_subset hUO]
  -- membership facts
  have memL : ∀ e, Sum.inl e ∈ M ∪ A → e ∈ F ∪ O := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp he
        have : a = e := Sum.inl_injective hae
        subst this
        rcases Finset.mem_union.mp ha with ha | ha
        · exact Finset.mem_union_left O ha
        · exact Finset.mem_union_right F (hUO ha)
      · obtain ⟨a, _, hae⟩ := Finset.mem_map.mp he
        cases hae
    · obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp he
      have : a = e := Sum.inl_injective hae
      subst this
      exact Finset.mem_union_right F (Finset.mem_sdiff.mp ha).1
  have memR : ∀ e, Sum.inr e ∈ M ∪ A → e ∈ U := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨a, _, hae⟩ := Finset.mem_map.mp he
        cases hae
      · obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp he
        have : a = e := Sum.inr_injective hae
        subst this
        exact ha
    · obtain ⟨a, _, hae⟩ := Finset.mem_map.mp he
      cases hae
  -- an ordinary or trigger edge never meets a pinned pair
  have cross : ∀ e ∈ F ∪ O, ∀ f ∈ U, ∀ s s' : Bool,
      (if s then ends (e, true) else ends (e, false)) ≠
        (if s' then D.column ((key f).1, !(key f).2) else D.row (key f).1 (!(key f).2)) := by
    intro e he f hf s s' h
    have hocc : (!(key f).2) ∈ D.occupied (key f).1 := by rw [hUocc f hf]; simp
    cases s <;> cases s' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · rcases Finset.mem_union.mp he with heF | heO
      · exact P.htf e heF _ _ hocc h
      · exact H.hfree e heO _ _ hocc h
    · exact H.hrow e he _ _ h
    · rw [H.hcol e he] at h
      exact D.row_column_ne _ _ hocc _ _ h.symm
    · rw [H.hcol e he] at h
      have hk := D.column.injective h
      rcases Finset.mem_union.mp he with heF | heO
      · have h0 := H.htrigger e heF
        rw [congrArg Prod.fst hk] at h0
        rw [h0] at hocc
        simp at hocc
      · have h0 := H.hordinary e heO
        rw [hk] at h0
        exact h0 hocc
  have hinj : ∀ x ∈ M ∪ A, ∀ y ∈ M ∪ A, ∀ s s' : Bool,
      (if s then pinRight D ends key x else pinLeft D ends key x) =
        (if s' then pinRight D ends key y else pinLeft D ends key y) → x = y ∧ s = s' := by
    intro x hx y hy s s' h
    rcases x with e | e <;> rcases y with f | f
    · have he := memL e hx
      have hf := memL f hy
      have h' : ends (e, s) = ends (f, s') := by
        cases s <;> cases s' <;> simpa [pinLeft, pinRight] using h
      have := ends.injective h'
      simp only [Prod.mk.injEq] at this
      exact ⟨by rw [this.1], this.2⟩
    · exact absurd h (by simpa [pinLeft, pinRight] using cross e (memL e hx) f (memR f hy) s s')
    · exact absurd h.symm (by simpa [pinLeft, pinRight] using cross f (memL f hy) e (memR e hx) s' s)
    · have he := memR e hx
      have hf := memR f hy
      have hoe : (!(key e).2) ∈ D.occupied (key e).1 := by rw [hUocc e he]; simp
      have hof : (!(key f).2) ∈ D.occupied (key f).1 := by rw [hUocc f hf]; simp
      have heO := hUO he
      have hne : D.occupied (key e).1 ≠ ∅ := by rw [hUocc e he]; simp
      cases s <;> cases s' <;> simp only [pinLeft, pinRight, Bool.false_eq_true, ite_false,
        ite_true] at h
      · have hij := P.hown _ _ _ _ hoe hof h
        exact ⟨by rw [H.unique e f heO (hUO hf) hij.symm hne], rfl⟩
      · exact (D.row_column_ne _ _ hoe _ _ h).elim
      · exact (D.row_column_ne _ _ hof _ _ h.symm).elim
      · have hk := congrArg Prod.fst (D.column.injective h)
        exact ⟨by rw [H.unique e f heO (hUO hf) hk.symm hne], rfl⟩
  have hev := mixed_eval (pinLeft D ends key) (pinRight D ends key) M A hMA hinj
  rw [hcardM, hcardA] at hev
  rw [← hev]
  apply finiteAverage_congr
  intro σ
  unfold gInd bankRequirementIndicator bankMatches
  rw [← realIndicator_prod, Finset.prod_union hMr, Finset.prod_map, Finset.prod_map,
    Finset.prod_map, Finset.prod_union hFU]
  simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, pinLeft, pinRight,
    matchInd, pinInd, Finset.prod_mul_distrib]
  ring

/-- **The exact marked bank identity.** -/
theorem marked_bank_exact [Fintype B] {F O : Finset E} (H : ExactBankHyp D ends key F O)
    (P : PinHyp D ends F) :
    markedBankEventMass D Finset.univ (fun σ => bankMatches ends F σ ∧ bankAvoids ends O σ) =
      ∑ U ∈ (occOrd D key O).powerset, (-1 : ℝ) ^ U.card *
        (bankQ ((Fintype.card V : ℝ) - 1) (F.card + 2 * U.card) *
          bankAvoidance ((Fintype.card V : ℝ) - 1 - 2 * ((F.card + 2 * U.card : ℕ) : ℝ))
            (O.card - U.card)) := by
  classical
  rw [markedBankEventMass_average]
  have h0 : ∀ σ, realIndicator (bankMatches ends F σ ∧ bankAvoids ends O σ) *
      completionDensity D Finset.univ σ =
      gInd D ends key F O ∅ σ * completionDensity D Finset.univ σ := by
    intro σ
    simp [gInd, bankRequirementIndicator_event]
  rw [finiteAverage_congr h0,
    gInd_density H Finset.univ ∅ (Finset.empty_subset _) (by simp)]
  have hf : (occOrd D key O).filter (fun e => (key e).1 ∈ Finset.univ) = occOrd D key O :=
    Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)
  rw [hf]
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.empty_union, gInd_eval H P U (Finset.mem_powerset.mp hU)]

end Final

end PoissonReserve.Paper1
