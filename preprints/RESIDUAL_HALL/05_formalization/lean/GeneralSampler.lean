import GeneralCycle
noncomputable section
namespace ResidualHall.General
open Finset PoissonReserve PoissonReserve.R019
open ResidualHall.Private (draw proposal marked gateWeight project_product project_private)
set_option maxHeartbeats 3500000

variable {s : ℕ} [NeZero s] [hs : Fact (3 ≤ s)]
variable (d : ℕ) [size : Fact (4*s ≤ d+1)] [odd : Fact (Odd d)]
omit size odd
local notation "I" => (Fin s)
local notation "CycR" => (I ⊕ I)
local notation "CycV" => (CycR ⊕ ((I × Bool) ⊕ Fin (d+1-4*s)))
local notation "Aux" => (MarkedAuxiliary I CycR)
local notation "Sample" => (MarkedRescueSample I CycR CycV)
local notation "Bank" => (BankState CycV)
local notation "α₀" => (Extension.alpha d)
local notation "z₀" => (Extension.rate d)
local notation "Bits" => (I → Bool)

def project (w : Sample) (i : I) :=
  draw (w.1.1.1 i) (w.1.1.2.1 i) (w.1.1.2.2 (.inl i)) (w.2 (.inl i))

theorem canonical (u : I → InjectionState) (i : I) (b : Bool) :
    canonicalEdge cycleNet u i b = (i,injectionRow (u i) (boolColumn b),boolColumn b) := by
  obtain ⟨h1,h2,h3⟩ := canonicalEdge_spec cycleNet u i b
  simp only [cycleNet,cycleIncidence,cycSlot] at h1 h2 h3
  rw [ite_eq_left h1] at h2
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem unavailable (u : I → InjectionState) (i : I) :
    markedRowAvailable cycleNet u (.inl i) true = false := by
  unfold markedRowAvailable
  apply decide_eq_false
  rintro ⟨p,h⟩
  unfold canonicalRequestKey at h
  generalize canonicalEdge cycleNet u p.1 p.2 = e at h
  simp only [cycleNet,cycleIncidence,cycRow,cycLabel,Prod.mk.injEq] at h
  split_ifs at h <;> simp_all

set_option maxHeartbeats 1500000 in
theorem output_iff (w : Sample) (i : I) :
    (i,0,0) ∈ markedPathOutput cycleNet (cycleEmb d) w ↔
    proposal (project d w i) = true ∧
      (marked (project d w i) = true ∨ ¬canonicalBankHit cycleNet (cycleEmb d) w.1.1.1 w.1.2 (i,false)) := by
  have key : (i,0,0) ∈ markedPathOutput cycleNet (cycleEmb d) w ↔
      injectionRow (w.1.1.1 i) 0 = 0 ∧
      markedRowLabels cycleNet (cycleEmb d) w.1.1 w.1.2 w.2 (.inl i) = some false := by
    unfold markedPathOutput markedRescueOutput
    constructor
    · intro h
      obtain ⟨⟨j,b⟩,hh,he⟩ := mem_image.mp h
      have hr := (mem_filter.mp hh).2
      unfold canonicalRequestKey at hr
      dsimp only at hr
      rw [he] at hr
      rw [canonical] at he
      have e := Prod.mk.inj he
      dsimp only at e
      obtain ⟨hj,e⟩ := e
      subst j
      cases b
      · exact ⟨(Prod.mk.inj e).1,hr⟩
      · have := (Prod.mk.inj e).2
        contradiction
    · rintro ⟨hi,h⟩
      have he : canonicalEdge cycleNet w.1.1.1 i false = (i,0,0) := by
        rw [canonical]; change (i,injectionRow (w.1.1.1 i) 0,0) = _; rw [hi]
      refine mem_image.mpr ⟨(i,false),mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
      unfold canonicalRequestKey
      dsimp only
      rw [he]
      exact h
  rw [key]
  by_cases h : injectionRow (w.1.1.1 i) 0 = 0
  · have e : canonicalRequestKey cycleNet w.1.1.1 (i,false) = (.inl i,false) := by
      unfold canonicalRequestKey
      dsimp only
      rw [canonical]
      simp [boolColumn,h,cycleNet,cycleIncidence,cycRow,cycLabel]
    have va := markedRowAvailable_at cycleNet w.1.1.1 (i,false)
    have op := markedRowOpened_at cycleNet w.1.1 (i,false)
    have bk := markedRowBank_at cycleNet (cycleEmb d) w.1.1 w.1.2 (i,false)
    rw [e] at va op bk
    dsimp only at va op bk
    have sh : cycleNet.rowShared (.inl i) = false := rfl
    by_cases hb : canonicalBankHit cycleNet (cycleEmb d) w.1.1.1 w.1.2 (i,false) <;>
      cases hc : w.1.1.2.2 (.inl i) <;> cases hg : w.1.1.2.1 i <;> cases ht : w.2 (.inl i) <;>
      simp [markedRowLabels,markedRowPlan,rescueRowPlan,rescueRowOutput,sh,va,op,bk,
        unavailable,proposal,project,draw,marked,h,hb,hc,hg,ht]
  · simp [proposal,project,draw,h]

def rescue : Sample → ℝ := markedPathWeight cycleNet (cycleEmb d) (d:ℝ) 1

theorem rate_exact (i : I) : rescueActivationRate cycleNet (d:ℝ) 1 (.inl i) = α₀ := by
  have h : cycleNet.rowShared (.inl i) = false := rfl
  rw [rescueActivationRate,h]; rfl


def proposals (w : Sample) := univ.filter fun i => proposal (project d w i) = true
def exposed (T : Finset I) (w : Sample) := T.filter fun i => marked (project d w i) = false
def spent (w : Sample) := univ.filter fun i : I => (i,0,0) ∈ markedPathOutput cycleNet (cycleEmb d) w

include size odd in
theorem normalized : probabilityWeights (rescue (s:=s) d) := by
  let := has_bank (s:=s) d
  have hh := size.out
  have hi := hs.out
  exact markedPathWeight_probability cycleNet (cycleEmb d) _ _
    (by exact_mod_cast (show 5 ≤ d by omega)) zero_le_one le_rfl

def ends : I × Bool ↪ CycV where
  toFun x := if x.2 then .inr (.inl (x.1,false)) else .inl (.inl x.1)
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp_all

theorem proposed_edge {w : Sample} {i : I} (hi : i ∈ proposals d w) :
    canonicalEdge cycleNet w.1.1.1 i false = (i,0,0) := by
  have p := (mem_filter.mp hi).2
  simp only [project,proposal,draw,Bool.and_eq_true,decide_eq_true_eq] at p
  rw [canonical]
  change (i,injectionRow (w.1.1.1 i) 0,0) = _
  rw [p.1]

theorem no_owner (w : Sample) (T : Finset I) (ht : T ⊆ proposals d w)
    (i : I) (hi : i ∈ exposed d T w) :
    false ∉ markedOccupied cycleNet w.1.1 i := by
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  have hp := (mem_filter.mp (ht hi)).2
  simp only [project,proposal,draw,Bool.and_eq_true,decide_eq_true_eq] at hp
  intro h
  have he := proposed_edge d (ht hi)
  simp only [markedOccupied,mem_filter,mem_univ,true_and,he] at h
  have cat : w.1.1.2.2 (.inl i) = false := h.2
  simp [marked,project,draw,hp.1,cat,h.1] at hn

def data (θ : Aux) := markedOwnedColumnData cycleNet (cycleEmb d) θ
def row1 (θ : Aux) (i : I) := cycleNet.row (canonicalEdge cycleNet θ.1 i true)

theorem own_inj (θ : Aux) (i j : I) (hi : true ∈ (data d θ).occupied i)
    (hj : true ∈ (data d θ).occupied j) (eq : row1 θ i = row1 θ j) : i = j := by
  have h := (mem_filter.mp hi).2.2
  have k := (mem_filter.mp hj).2.2
  change θ.2.2 (row1 θ i) = _ at h
  change θ.2.2 (row1 θ j) = _ at k
  rw [eq] at h
  have z := h.symm.trans k
  unfold row1 at eq
  rw [canonical,canonical] at eq z
  by_contra hn
  exact (differing _ _ eq hn).1 z

def sharedIndex (θ : Aux) (i : I) : I := if injectionRow (θ.1 i) 1 = 1 then i-1 else i

theorem row_shared (θ : Aux) (i : I) (hi : injectionRow (θ.1 i) 0 = 0) :
    row1 θ i = .inr (sharedIndex θ i) := by
  unfold row1
  rw [canonical]
  change cycRow (i,injectionRow (θ.1 i) 1,1) = _
  have h : injectionRow (θ.1 i) 1 ≠ 0 := by
    exact (show ∀ x : InjectionState, injectionRow x 0 = 0 → injectionRow x 1 ≠ 0 by decide) _ hi
  simp [cycRow,sharedIndex,h]
  split <;> rfl

def drow (θ : Aux) (U : Finset I) : I ⊕ ↥U → CycR :=
  Sum.elim Sum.inl (fun i => Sum.inr (sharedIndex θ i))
def dcol (U : Finset I) : I ⊕ ↥U → I × Bool :=
  Sum.elim (fun i => (i,false)) (fun i => (i.val,true))

def joined (θ : Aux) (U : Finset I) (hu : Set.InjOn (sharedIndex θ) ↑U) :
    (I ⊕ ↥U) × Bool ↪ CycV where
  toFun p := if p.2 then .inr (.inl (dcol U p.1)) else .inl (drow θ U p.1)
  inj' := by
    have r : Function.Injective (drow θ U) := by
      rintro (a|a) (b|b) h <;> simp [drow] at h ⊢
      · exact h
      · exact Subtype.ext (hu a.property b.property h)
    have c : Function.Injective (dcol U) := by
      rintro (a|a) (b|b) h <;> simp [dcol] at h ⊢
      · exact h
      · exact h
    rintro ⟨x,b⟩ ⟨y,d⟩ he
    cases b <;> cases d <;> simp [r.eq_iff,c.eq_iff] at he ⊢ <;> assumption

def retHit (θ : Aux) (i : I) (σ : Bank) :=
  bankPartner σ (.inl (row1 θ i)) = (.inr (.inl (i,true)) : CycV)

include size odd in
theorem joined_mass (θ : Aux) (R U : Finset I)
    (hp : ∀ i ∈ U, injectionRow (θ.1 i) 0 = 0)
    (ho : ∀ i ∈ U, true ∈ (data d θ).occupied i) :
    finiteAverage (fun σ => realIndicator
      (bankMatches (ends d) R σ ∧ ∀ i ∈ U, retHit d θ i σ)) =
    1 / bankDenominator (d:ℝ) (R.card + U.card) := by
  let := has_bank (s:=s) d
  have inj : Set.InjOn (sharedIndex θ) ↑U := by
    intro i hi j hj e
    apply own_inj d θ i j (ho i hi) (ho j hj)
    rw [row_shared θ i (hp i hi),row_shared θ j (hp j hj),e]
  let E := joined d θ U inj
  let S : Finset (I ⊕ ↥U) := R.disjSum univ
  have key (σ : Bank) :
      (bankMatches (ends d) R σ ∧ ∀ i ∈ U, retHit d θ i σ) ↔ bankMatches E S σ := by
    constructor
    · rintro ⟨hs,ht⟩ (i|i) hi
      · exact hs i (by simpa [S] using hi)
      · have h := ht i i.property
        rw [retHit,row_shared θ i (hp i i.property)] at h
        exact h
    · intro h
      constructor
      · intro i hi
        exact h (.inl i) (by simp [S,hi])
      · intro i hi
        rw [retHit,row_shared θ i (hp i hi)]
        exact h (.inr ⟨i,hi⟩) (by simp [S])
  simp_rw [key]
  rw [finiteAverage_indicator_bank, concrete_uniformBank_inclusions,card_vertices d]
  simp [S]

def owned (θ : Aux) (i : I) : ℝ := realIndicator (true ∈ (data d θ).occupied i)
def exactHits (θ : Aux) (R : Finset I) :=
  ∑ U ∈ R.powerset, (∏ i ∈ U, owned d θ i) / bankDenominator (d:ℝ) (R.card + U.card)

include size odd in
theorem exact_bank (θ : Aux) (R : Finset I)
    (hp : ∀ i ∈ R, injectionRow (θ.1 i) 0 = 0)
    (ho : ∀ i ∈ R, false ∉ (data d θ).occupied i) :
    markedBankEventMass (data d θ) univ (bankMatches (ends d) R) = exactHits d θ R := by
  let D := data d θ
  let h := has_bank (s:=s) d
  have key (i : I) (hi : i ∈ univ \ R) (σ : Bank) :
      realIndicator (bankMatches (ends d) R (bankRelabel (completionColumnSwap D i) σ)) =
        realIndicator (bankMatches (ends d) R σ) := by
    apply congrArg realIndicator
    apply propext
    apply bankMatches_relabel_fixed
    intro v hv
    obtain ⟨⟨j,t⟩,hj,rfl⟩ := mem_map.mp hv
    have hn : j ≠ i := by
      intro eq
      subst j
      exact (mem_sdiff.mp hi).2 (mem_product.mp hj).1
    have ends_apply (j : I) (b : Bool) :
        ends d (j,b) = if b then Sum.inr (Sum.inl (j,false)) else Sum.inl (Sum.inl j) := rfl
    apply Equiv.swap_apply_of_ne_of_ne <;> cases t <;>
      simp [ends_apply,D,data,markedOwnedColumnData,cycleEmb,hn]
  rw [markedBankEventMass_average]
  have hc := completionDensity_cancel_disjoint D (univ \ R) R sdiff_disjoint (fun σ => realIndicator (bankMatches (ends d) R σ)) key
  rw [sdiff_union_of_subset (subset_univ R)] at hc
  refine hc.trans ?_
  have hh (σ : Bank) :
      realIndicator (bankMatches (ends d) R σ) * completionDensity D R σ =
      realIndicator (bankMatches (ends d) R σ) *
        ∏ i ∈ R, (1 + realIndicator (true ∈ D.occupied i ∧ retHit d θ i σ)) := by
    by_cases hb : bankMatches (ends d) R σ
    · apply congrArg (realIndicator (bankMatches (ends d) R σ) * ·)
      apply prod_congr rfl
      intro i hi
      have hf : false ∉ D.occupied i := ho i hi
      by_cases ht : true ∈ D.occupied i
      · have eq : D.occupied i = {true} := by ext b; cases b <;> simp [ht,hf]
        have ha : (Sum.inl (.inl i) : CycV) ≠ D.row i true := by
          change Sum.inl (.inl i) ≠ (Sum.inl (row1 θ i) : CycV)
          rw [row_shared θ i (hp i hi)]
          simp
        rw [completionKappa_singleton_on_birth D i true eq σ _ ha (hb i hi)]
        have hh' : (true ∈ D.occupied i ∧ retHit d θ i σ) ↔
            bankPartner σ (D.row i true) = D.column (i,true) := by
          exact ⟨fun k => k.2,fun k => ⟨ht,k⟩⟩
        rw [hh']
        unfold realIndicator
        by_cases y : bankPartner σ (D.row i true) = D.column (i,true)
        · rw [ite_eq_left y,ite_eq_left y]
        · rw [ite_eq_right y,ite_eq_right y]
      · have eq : D.occupied i = ∅ := by ext b; cases b <;> simp [ht,hf]
        simp [completionKappa_empty D i eq,realIndicator,ht]
    · simp [realIndicator,hb]
  simp_rw [hh]
  rw [finiteAverage_bonus_expansion]
  apply sum_congr rfl
  intro U hU
  have hs := mem_powerset.mp hU
  simp only [owned,realIndicator_prod]
  by_cases hu : ∀ i ∈ U, true ∈ D.occupied i
  · have he (σ : Bank) : (∀ i ∈ U, true ∈ D.occupied i ∧ retHit d θ i σ) ↔
        ∀ i ∈ U, retHit d θ i σ :=
      ⟨fun g i hi => (g i hi).2,fun g i hi => ⟨hu i hi,g i hi⟩⟩
    simp_rw [he]
    rw [show realIndicator (∀ i ∈ U, true ∈ (data d θ).occupied i) = 1 by exact ite_eq_left hu]
    exact joined_mass d θ R U (fun i hi => hp i (hs hi)) hu
  · push Not at hu
    obtain ⟨i,hi,hn⟩ := hu
    have no (σ : Bank) : ¬(∀ j ∈ U, true ∈ D.occupied j ∧ retHit d θ j σ) :=
      fun H => hn (H i hi).1
    have no' : ¬(∀ j ∈ U, true ∈ (data d θ).occupied j) := fun H => hn (H i hi)
    simp [realIndicator,no,no',finiteAverage]


local notation "LocalObs" => (I → Bits → InjectionState → Bool → Bool → Bool → ℝ)
def observe (f : LocalObs) (w : Sample) (i : I) :=
  f i (fun j => w.1.1.2.2 (.inr j)) (w.1.1.1 i) (w.1.1.2.1 i)
    (w.1.1.2.2 (.inl i)) (w.2 (.inl i))
def evalLoc (f : LocalObs) (v : Bits) (i : I) :=
  ∑ x : InjectionState, (1/6:ℝ) * ∑ g, gateWeight g * ∑ c : Bool, (1/2:ℝ) *
      ∑ a, binaryClockWeight α₀ a * f i v x g c a

def bitsMass (v : Bits) := productChoiceWeight (fun _ _ => (1/2:ℝ)) v

include size odd in
theorem fine_projection (f : LocalObs) :
    ∑ w, rescue d w * ∏ i, observe d f w i =
    ∑ v, bitsMass v * ∏ i, evalLoc d f v i := by
  let := has_bank (s:=s) d
  let r := rescueActivationRate (cycleNet (s:=s)) (d:ℝ) 1
  let bank (θ : Aux) := markedBankWeight (markedOwnedColumnData cycleNet (cycleEmb d) θ) univ
  let K (θ : Aux) (i : I) := ∑ a, binaryClockWeight α₀ a *
    f i (fun j => θ.2.2 (.inr j)) (θ.1 i) (θ.2.1 i) (θ.2.2 (.inl i)) a
  have phase (θ : Aux) :
      (∑ σ : BankState CycV, ∑ a : CycR → Bool,
        rescue d ((θ,σ),a) * ∏ i, observe d f ((θ,σ),a) i) =
      markedAuxiliaryWeight θ * ∏ i, K θ i := by
    have h : ∑ σ, bank θ σ = 1 := (markedBankWeight_probability _ _).2
    let F := fun (i : I) => f i (fun j => θ.2.2 (.inr j)) (θ.1 i) (θ.2.1 i) (θ.2.2 (.inl i))
    have ha : (∑ a : CycR → Bool,
        clockBinaryWeight r a * ∏ i, F i (a (.inl i))) = ∏ i, K θ i := by
      simpa only [r,rate_exact,K,F,clockBinaryWeight] using project_private
        (fun j => binaryClockWeight (r j)) F (by intro i; simp [binaryClockWeight])
    change (∑ σ, ∑ a, markedAuxiliaryWeight θ * bank θ σ * clockBinaryWeight r a *
      (∏ i, F i (a (.inl i)))) = _
    simp only [mul_assoc,← mul_sum,ha,← sum_mul,h,one_mul]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [phase]
  rw [Fintype.sum_prod_type]
  let G (u : I → InjectionState) (g : Bits) (v : Bits) (i : I) (c : Bool) :=
    ∑ a, binaryClockWeight α₀ a * f i v (u i) (g i) c a
  have splitCat (u : I → InjectionState) (g : Bits) :
      (∑ c : CycR → Bool, productChoiceWeight (fun _ _ => (1/2:ℝ)) c *
        ∏ i, K (u,g,c) i) =
      ∑ v, bitsMass v * ∏ i, ∑ c : Bool, (1/2:ℝ) * G u g v i c := by
    rw [← (Equiv.sumArrowEquivProdArrow I I Bool).symm.sum_comp, Fintype.sum_prod_type,
      sum_comm]
    apply sum_congr rfl
    intro v _
    rw [← project_product (fun _ : I => fun _ : Bool => (1/2:ℝ)) (G u g v), mul_sum]
    apply sum_congr rfl
    intro c _
    simp only [productChoiceWeight,Fintype.prod_sum_type,bitsMass,G,K,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl,Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    ring
  let W (g : Bits) := productChoiceWeight (fun _ => gateWeight) g
  change (∑ u : I → InjectionState, ∑ x : Bits × (CycR → Bool),
    injectionProductWeight u * W x.1 * productChoiceWeight (fun _ _ => 1/2) x.2 *
      ∏ i, K (u,x) i) = _
  simp only [Fintype.sum_prod_type,mul_assoc,← mul_sum]
  simp_rw [splitCat]
  let T (v : Bits) (i : I) (x : InjectionState) (g : Bool) :=
    ∑ c : Bool, (1/2:ℝ) * ∑ a, binaryClockWeight α₀ a * f i v x g c a
  have gate (u : I → InjectionState) :
      (∑ g, W g * ∑ v, bitsMass v * ∏ i, ∑ c : Bool, (1/2:ℝ) * G u g v i c) =
      ∑ v, bitsMass v * ∏ i, ∑ g, gateWeight g * T v i (u i) g := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [← project_product (fun _ : I => gateWeight) (fun i => T v i (u i)),mul_sum]
    apply sum_congr rfl
    intro g _
    exact mul_left_comm _ _ _
  change (∑ u, injectionProductWeight u *
    ∑ g, W g * ∑ v, bitsMass v * ∏ i, ∑ c : Bool, (1/2:ℝ) * G u g v i c) = _
  simp_rw [gate]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  unfold evalLoc
  rw [← project_product (fun _ : I => fun _ : InjectionState => (1/6:ℝ))
    (fun i x => ∑ g, gateWeight g * T v i x g),mul_sum]
  apply sum_congr rfl
  intro u _
  exact mul_left_comm _ _ _

def localEvent (T R U : Finset I) : LocalObs := fun i v x g c a =>
  if i ∈ T then
    if proposal (draw x g c a) then
      if i ∈ R then
        if marked (draw x g c a) then 0 else
          if i ∈ U then
            if g then
              if injectionRow x 1 = 1 then (if v (i-1) then 0 else 1)
              else (if v i then 1 else 0)
            else 0
          else 1
      else 1
    else 0
  else 1

omit hs in
theorem local_eval (T R U : Finset I) (v : Bits) (i : I) :
    evalLoc d (localEvent T R U) v i =
      if i ∈ T then
        if i ∈ R then
          if i ∈ U then α₀/16 * Extension.arrowsAt v i else z₀-1/8
        else z₀
      else 1 := by
  by_cases ht : i ∈ T
  · by_cases hr : i ∈ R
    · by_cases hu : i ∈ U
      · cases h : v i <;> cases k : v (i-1) <;>
          norm_num [evalLoc,localEvent,ht,hr,hu,InjectionState,Fin.sum_univ_succ,
            Fintype.sum_bool,gateWeight,draw,proposal,marked,injectionRow,
            binaryClockWeight,Extension.arrowsAt,h,k] <;> ring
      · norm_num [evalLoc,localEvent,ht,hr,hu,InjectionState,Fin.sum_univ_succ,
          Fintype.sum_bool,gateWeight,draw,proposal,marked,injectionRow,
          binaryClockWeight,Extension.rate]; ring
    · norm_num [evalLoc,localEvent,ht,hr,InjectionState,Fin.sum_univ_succ,
        Fintype.sum_bool,gateWeight,draw,proposal,injectionRow,binaryClockWeight,Extension.rate]; ring
  · norm_num [evalLoc,localEvent,ht,InjectionState,Fin.sum_univ_succ,Fintype.sum_bool,
      gateWeight,binaryClockWeight]

theorem observe_entry (T R U : Finset I) (w : Sample) (i : I) :
    observe d (localEvent T R U) w i =
    if i ∈ T then
      if proposal (project d w i) then
        if i ∈ R then
          if marked (project d w i) then 0 else
            if i ∈ U then owned d w.1.1 i else 1
        else 1
      else 0
    else 1 := by
  have key (h : proposal (project d w i) = true) :
      owned d w.1.1 i = if w.1.1.2.1 i then
        if injectionRow (w.1.1.1 i) 1 = 1 then
          (if w.1.1.2.2 (.inr (i-1)) then 0 else 1)
        else (if w.1.1.2.2 (.inr i) then 1 else 0)
      else 0 := by
    simp only [proposal,project,draw,Bool.and_eq_true,decide_eq_true_eq] at h
    have q : injectionRow (w.1.1.1 i) 1 = 1 ∨ injectionRow (w.1.1.1 i) 1 = 2 :=
      (show ∀ u : InjectionState, injectionRow u 0 = 0 →
        injectionRow u 1 = 1 ∨ injectionRow u 1 = 2 by decide) _ h.1
    unfold owned
    change realIndicator (true ∈ markedOccupied cycleNet w.1.1 i) = _
    simp only [markedOccupied,mem_filter,mem_univ,true_and,canonical]
    rcases q with h1|h1 <;> cases hg : w.1.1.2.1 i <;>
      cases ha : w.1.1.2.2 (.inr i) <;> cases hb : w.1.1.2.2 (.inr (i-1)) <;>
      simp [realIndicator,cycleNet,cycleIncidence,cycRow,cycLabel,boolColumn,h1,ha,hb]
  by_cases h : proposal (project d w i) = true
  · rw [key h]
    rfl
  · unfold project at h
    simp [observe,localEvent,project,h]

theorem obs_prod (T R U : Finset I) (hr : R ⊆ T) (hu : U ⊆ R) (w : Sample) :
    (∏ i, observe d (localEvent T R U) w i) =
      if T ⊆ proposals d w ∧ R ⊆ exposed d T w then ∏ i ∈ U, owned d w.1.1 i else 0 := by
  by_cases h : T ⊆ proposals d w ∧ R ⊆ exposed d T w
  · rw [ite_eq_left h]
    have e (i : I) : observe d (localEvent T R U) w i =
        if i ∈ U then owned d w.1.1 i else 1 := by
      rw [observe_entry]
      by_cases ht : i ∈ T
      · have p := (mem_filter.mp (h.1 ht)).2
        by_cases hi : i ∈ R
        · simp [ht,hi,p,(mem_filter.mp (h.2 hi)).2]
        · simp [ht,hi,p,mt (@hu i) hi]
      · simp [ht,show i ∉ U from fun hi => ht (hr (hu hi))]
    simp_rw [e]
    exact prod_ite_mem_eq _ _
  · rw [ite_eq_right h]
    by_cases hp : T ⊆ proposals d w
    · obtain ⟨i,hi,hn⟩ := not_subset.mp (fun hs => h ⟨hp,hs⟩ : ¬ R ⊆ exposed d T w)
      have m : marked (project d w i) = true := by
        cases he : marked (project d w i)
        · exact False.elim (hn (mem_filter.mpr ⟨hr hi,he⟩))
        · rfl
      exact prod_eq_zero (mem_univ i) (by simp [observe_entry,hr hi,hi,m])
    · obtain ⟨i,hi,hn⟩ := not_subset.mp hp
      simp [proposals] at hn
      exact prod_eq_zero (mem_univ i) (by simp [observe_entry,hi,hn])

def massTerm (T R U : Finset I) :=
  z₀^(T.card-R.card)*(z₀-1/8)^(R.card-U.card)*(α₀/16)^U.card

omit hs in
theorem product_local (T R U : Finset I) (hr : R ⊆ T) (hu : U ⊆ R) (v : Bits) :
    (∏ i, evalLoc d (localEvent T R U) v i) =
      massTerm d T R U * ∏ i ∈ U, Extension.arrowsAt v i := by
  simp_rw [local_eval]
  rw [prod_ite_mem_eq]
  rw [← prod_sdiff hr,← prod_sdiff hu]
  have e₁ (i : I) (hi : i ∈ T \ R) := (mem_sdiff.mp hi).2
  have e₂ (i : I) (hi : i ∈ R \ U) := (mem_sdiff.mp hi).2
  unfold massTerm
  rw [← card_sdiff_of_subset hr,← card_sdiff_of_subset hu]
  let f := fun i => (if i ∈ R then
        if i ∈ U then α₀/16 * Extension.arrowsAt v i else z₀-1/8 else z₀)
  have a : ∏ i ∈ T \ R, f i = z₀^(T \ R).card := by
    rw [← prod_const]
    exact prod_congr rfl (fun i hi => ite_eq_right (e₁ i hi))
  have b : ∏ i ∈ R \ U, f i = (z₀-1/8)^(R \ U).card := by
    rw [← prod_const]
    exact prod_congr rfl (fun i hi => by simp [f,(mem_sdiff.mp hi).1,e₂ i hi])
  have c : ∏ i ∈ U, f i = (α₀/16)^U.card * ∏ i ∈ U, Extension.arrowsAt v i := by
    rw [← prod_const,← prod_mul_distrib]
    exact prod_congr rfl (fun i hi => by simp [f,hu hi,hi])
  change (∏ i ∈ T \ R, f i) * ((∏ i ∈ R \ U, f i)*(∏ i ∈ U, f i)) = _
  rw [a,b,c]
  ring

include size odd in
theorem exact_term (T R U : Finset I) (hr : R ⊆ T) (hu : U ⊆ R) :
    (∑ w, rescue d w * (if T ⊆ proposals d w ∧ R ⊆ exposed d T w then
       ∏ i ∈ U, owned d w.1.1 i else 0)) = massTerm d T R U * Extension.eta U := by
  simp_rw [← obs_prod d T R U hr hu]
  rw [fine_projection]
  simp_rw [product_local d T R U hr hu]
  unfold Extension.eta
  rw [mul_sum]
  exact sum_congr rfl (fun v _ => mul_left_comm _ _ _)

def slice (T R U : Finset I) (w : Sample) :=
  if T ⊆ proposals d w ∧ R ⊆ exposed d T w then ∏ i ∈ U, owned d w.1.1 i else 0

def joint (T R : Finset I) :=
  ∑ U ∈ R.powerset, massTerm d T R U * Extension.eta U / bankDenominator (d:ℝ) (R.card+U.card)

include size odd in
theorem integrated_hits (T R : Finset I) (hr : R ⊆ T) :
    (∑ w, rescue d w *
      ∑ U ∈ R.powerset, slice d T R U w / bankDenominator (d:ℝ) (R.card+U.card)) =
      joint d T R := by
  simp only [mul_sum,← mul_div_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro U hu
  rw [← sum_div]
  exact congrArg (· / bankDenominator (d:ℝ) (R.card+U.card))
    (exact_term d T R U hr (mem_powerset.mp hu))

/-- All proposals in T, and all specified unmarked private proposals in the bank. -/
def rejectEvent (T R : Finset I) (w : Sample) : ℝ :=
  if T ⊆ proposals d w ∧ R ⊆ exposed d T w then
    realIndicator (bankMatches (ends d) R w.1.2) else 0

include size odd in
theorem rejection_mass (T R : Finset I) (hr : R ⊆ T) :
    ∑ w, rescue d w * rejectEvent d T R w = joint d T R := by
  classical
  let h := has_bank (s:=s) d
  rw [← integrated_hits d T R hr]
  conv_lhs => rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro θ _
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  let w : Sample := ((θ,Classical.choice h),a)
  let b := markedBankWeight (data d θ) univ
  let c := markedAuxiliaryWeight θ * clockBinaryWeight (rescueActivationRate cycleNet (d:ℝ) 1) a
  have dec (σ : Bank) : rescue d ((θ,σ),a) = c * b σ := by
    unfold rescue markedPathWeight markedJointWeight c b data
    dsimp only
    ring
  have hb : ∑ σ, b σ = 1 := (markedBankWeight_probability _ _).2
  have prop (σ : Bank) : proposals d ((θ,σ),a) = proposals d w := rfl
  have expo (σ : Bank) : exposed d T ((θ,σ),a) = exposed d T w := rfl
  simp only [rejectEvent,slice,prop,expo,dec]
  by_cases ok : T ⊆ proposals d w ∧ R ⊆ exposed d T w
  · simp only [ite_eq_left ok,mul_assoc,← mul_sum,← sum_mul,hb,one_mul]
    apply congrArg (c * ·)
    have hp (i : I) (hi : i ∈ R) : injectionRow (θ.1 i) 0 = 0 := by
      have p := (mem_filter.mp (ok.1 (hr hi))).2
      simp only [project,proposal,draw,Bool.and_eq_true,decide_eq_true_eq] at p
      exact p.1
    have eb := exact_bank d θ R hp (fun i hi => no_owner d w T ok.1 i (ok.2 hi))
    refine Eq.trans ?_ eb
    unfold markedBankEventMass
    apply sum_congr rfl
    intro σ _
    by_cases a : bankMatches (ends d) R σ <;> simp [realIndicator,a,b]
  · simp [ok]

include size odd in
theorem equation10 (T R : Finset I) (hr : R ⊆ T) :
    ∑ w, rescue d w * rejectEvent d T R w =
      z₀^(T.card-R.card) * ∑ U ∈ R.powerset,
        (z₀-1/8)^(R.card-U.card)*(α₀/16)^U.card*Extension.eta U /
          bankDenominator d (R.card+U.card) := by
  rw [rejection_mass d T R hr,joint,mul_sum]
  apply sum_congr rfl
  intro U _
  unfold massTerm
  ring

theorem survives (w : Sample) (T : Finset I) (ht : T ⊆ proposals d w) :
    T ⊆ spent d w ↔ bankAvoids (ends d) (exposed d T w) w.1.2 := by
  have key (i : I) (hi : i ∈ T) :
      canonicalBankHit cycleNet (cycleEmb d) w.1.1.1 w.1.2 (i,false) ↔
        bankPartner w.1.2 (ends d (i,false)) = ends d (i,true) := by
    unfold canonicalBankHit
    dsimp only
    rw [proposed_edge d (ht hi)]
    rfl
  constructor
  · intro ok i hi
    obtain ⟨h,m⟩ := mem_filter.mp hi
    have e := ((output_iff d w i).mp (mem_filter.mp (ok h)).2).2
    exact fun hit => (e.resolve_left (by simp [m])) ((key i h).mpr hit)
  · intro ok i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,(output_iff d w i).mpr ⟨(mem_filter.mp (ht hi)).2,?_⟩⟩
    cases hm : marked (project d w i)
    · exact Or.inr fun hit => ok i (mem_filter.mpr ⟨hi,hm⟩) ((key i hi).mp hit)
    · exact Or.inl rfl

theorem sieve_output (T : Finset I) (w : Sample) :
    (if T ⊆ spent d w then (1:ℝ) else 0) =
      ∑ R ∈ T.powerset, (-1:ℝ)^R.card * rejectEvent d T R w := by
  classical
  by_cases ht : T ⊆ proposals d w
  · have hs : (exposed d T w).powerset = T.powerset.filter (fun R => R ⊆ exposed d T w) := by
      ext R
      simp only [mem_filter,mem_powerset]
      exact ⟨fun h => ⟨h.trans (filter_subset _ _),h⟩,fun h => h.2⟩
    have e : realIndicator (bankAvoids (ends d) (exposed d T w) w.1.2) =
        ∑ R ∈ (exposed d T w).powerset, (-1:ℝ)^R.card *
          realIndicator (bankMatches (ends d) R w.1.2) :=
      realIndicator_avoidance_expansion (exposed d T w)
        (fun i => bankPartner w.1.2 (ends d (i,false)) = ends d (i,true))
    rw [hs,sum_filter] at e
    refine Eq.trans ?_ (e.trans ?_)
    · by_cases h : T ⊆ spent d w
      · simp [h,realIndicator,(survives d w T ht).mp h]
      · simp [h,realIndicator,mt (survives d w T ht).mpr h]
    · apply sum_congr rfl
      intro R _
      by_cases hr : R ⊆ exposed d T w <;> simp [rejectEvent,hr,ht]
  have no : ¬ T ⊆ spent d w := fun h => ht fun i hi => mem_filter.mpr
    ⟨mem_univ _,((output_iff d w i).mp (mem_filter.mp (h hi)).2).1⟩
  simp [no,rejectEvent,ht]

include size odd in
theorem projected (T : Finset I) :
    inclusionMass (rescue d) (spent d) T =
      Extension.privateLaw d z₀ (z₀-1/8) (α₀/16) T := by
  unfold inclusionMass Extension.privateLaw
  have term (w : Sample) : (if T ⊆ spent d w then rescue d w else 0) =
      ∑ R ∈ T.powerset, (-1:ℝ)^R.card * (rescue d w * rejectEvent d T R w) := by
    rw [show (if T ⊆ spent d w then rescue d w else 0) =
        rescue d w * (if T ⊆ spent d w then (1:ℝ) else 0) by split <;> simp,
        sieve_output d T w,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [term]
  rw [sum_comm]
  apply sum_congr rfl
  intro R hr
  rw [← mul_sum,rejection_mass d T R (mem_powerset.mp hr)]
  rfl
end ResidualHall.General
