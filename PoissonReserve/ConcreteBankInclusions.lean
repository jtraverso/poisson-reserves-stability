module

public import PoissonReserve.ConcreteBank
public import PoissonReserve.UniformBank

/-! Exact inclusion recurrence for the concrete uniform matching bank. -/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E V : Type*}

def bankEndpointSet (ends : E × Bool ↪ V) (S : Finset E) : Finset V :=
  (S ×ˢ (Finset.univ : Finset Bool)).map ends

def bankMatches (ends : E × Bool ↪ V) (S : Finset E) (σ : BankState V) : Prop :=
  ∀ e ∈ S, bankPartner σ (ends (e, false)) = ends (e, true)

theorem bankEndpointSet_mem (ends : E × Bool ↪ V) (S : Finset E) (e : E)
    (t : Bool) : ends (e, t) ∈ bankEndpointSet ends S ↔ e ∈ S := by
  simp [bankEndpointSet]

theorem bankEndpointSet_card (ends : E × Bool ↪ V) (S : Finset E) :
    (bankEndpointSet ends S).card = 2 * S.card := by
  simp [bankEndpointSet, Finset.card_product, Nat.mul_comm]

theorem bankMatches_empty (ends : E × Bool ↪ V) (σ : BankState V) :
    bankMatches ends ∅ σ := by simp [bankMatches]

theorem bankMatches_insert [DecidableEq E] (ends : E × Bool ↪ V) (S : Finset E) (e : E)
    (σ : BankState V) :
    bankMatches ends (insert e S) σ ↔
      bankMatches ends S σ ∧ bankPartner σ (ends (e, false)) = ends (e, true) := by
  simp [bankMatches, and_comm]

theorem bankMatches_partner (ends : E × Bool ↪ V) (S : Finset E)
    (σ : BankState V) (h : bankMatches ends S σ) (e : E) (he : e ∈ S) (t : Bool) :
    bankPartner σ (ends (e, t)) = ends (e, !t) := by
  cases t
  · exact h e he
  · have hp := congrArg (bankPartner σ) (h e he)
    rw [bankPartner_involutive σ] at hp
    exact hp.symm

theorem bankMatches_free_partner (ends : E × Bool ↪ V) (S : Finset E)
    (σ : BankState V) (h : bankMatches ends S σ) (a : V)
    (ha : a ∉ bankEndpointSet ends S) : bankPartner σ a ∉ bankEndpointSet ends S := by
  intro hp
  obtain ⟨⟨e, t⟩, het, hpair⟩ := Finset.mem_map.mp hp
  have he : e ∈ S := (Finset.mem_product.mp het).1
  have hv := bankMatches_partner ends S σ h e he t
  rw [hpair, bankPartner_involutive σ] at hv
  apply ha
  rw [hv]
  exact (bankEndpointSet_mem ends S e (!t)).2 he

theorem bankMatches_relabel_fixed (ends : E × Bool ↪ V) (S : Finset E)
    (g : V ≃ V) (hg : ∀ v ∈ bankEndpointSet ends S, g v = v) (σ : BankState V) :
    bankMatches ends S (bankRelabel g σ) ↔ bankMatches ends S σ := by
  have hp : ∀ e ∈ S,
      bankPartner (bankRelabel g σ) (ends (e, false)) = g (bankPartner σ (ends (e, false))) := by
    intro e he
    simpa only [hg _ ((bankEndpointSet_mem ends S e false).2 he)] using
      bankPartner_relabel g σ (ends (e, false))
  constructor
  · intro h e he
    apply g.injective
    rw [← hp e he, h e he, hg _ ((bankEndpointSet_mem ends S e true).2 he)]
  · intro h e he
    rw [hp e he, h e he, hg _ ((bankEndpointSet_mem ends S e true).2 he)]

theorem bankMatches_swap_free [DecidableEq V] (ends : E × Bool ↪ V) (S : Finset E)
    (b c : V) (hb : b ∉ bankEndpointSet ends S) (hc : c ∉ bankEndpointSet ends S)
    (σ : BankState V) :
    bankMatches ends S (bankRelabel (Equiv.swap b c) σ) ↔ bankMatches ends S σ := by
  apply bankMatches_relabel_fixed
  intro v hv
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he
    exact hb (he ▸ hv)
  · intro he
    exact hc (he ▸ hv)

def bankAvailablePartners [Fintype V] [DecidableEq V] (ends : E × Bool ↪ V) (S : Finset E) (a : V) : Finset V :=
  Finset.univ \ (insert a (bankEndpointSet ends S))

theorem bankAvailablePartners_mem [Fintype V] [DecidableEq V] (ends : E × Bool ↪ V) (S : Finset E) (a b : V) :
    b ∈ bankAvailablePartners ends S a ↔ b ≠ a ∧ b ∉ bankEndpointSet ends S := by
  simp [bankAvailablePartners]

theorem bankAvailablePartners_card [Fintype V] [DecidableEq V] (ends : E × Bool ↪ V) (S : Finset E) (a : V)
    (ha : a ∉ bankEndpointSet ends S) :
    (bankAvailablePartners ends S a).card = Fintype.card V - (2 * S.card + 1) := by
  rw [bankAvailablePartners, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Finset.card_insert_of_notMem ha, bankEndpointSet_card]

theorem bankMatches_mass_step [Fintype V] [DecidableEq V] [DecidableEq E] (ends : E × Bool ↪ V) (S : Finset E) (e : E)
    (he : e ∉ S) :
    ((Fintype.card V - (2 * S.card + 1) : ℕ) : ℝ) *
      bankMass (bankMatches ends (insert e S)) = bankMass (bankMatches ends S) := by
  let a := ends (e, false)
  let b := ends (e, true)
  let R := bankAvailablePartners ends S a
  have ha : a ∉ bankEndpointSet ends S := by
    simpa only [a, bankEndpointSet_mem] using he
  have hb : b ∉ bankEndpointSet ends S := by
    simpa only [b, bankEndpointSet_mem] using he
  have hba : b ≠ a := by
    intro h
    have hp := ends.injective h
    cases congrArg Prod.snd hp
  have hbR : b ∈ R := (bankAvailablePartners_mem ends S a b).2 ⟨hba, hb⟩
  have h := bankMass_uniform_allowed (bankMatches ends S) a b R hbR
    (fun σ hσ => (bankAvailablePartners_mem ends S a _).2
      ⟨bankPartner_ne σ a, bankMatches_free_partner ends S σ hσ a ha⟩)
    (fun c hc => ((bankAvailablePartners_mem ends S a c).1 hc).1)
    (fun c hc σ => bankMatches_swap_free ends S b c hb
      ((bankAvailablePartners_mem ends S a c).1 hc).2 σ)
  have hmass : bankMass (fun σ => bankMatches ends S σ ∧ bankPartner σ a = b) =
      bankMass (bankMatches ends (insert e S)) :=
    bankMass_congr (fun σ => (bankMatches_insert ends S e σ).symm)
  rw [hmass, bankAvailablePartners_card ends S a ha] at h
  exact h

theorem bankMatches_step_factor_pos [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E × Bool ↪ V) (S : Finset E) (e : E) (he : e ∉ S) :
    0 < ((Fintype.card V - (2 * S.card + 1) : ℕ) : ℝ) := by
  have ha : ends (e, false) ∉ bankEndpointSet ends S := by
    simpa only [bankEndpointSet_mem] using he
  have hb : ends (e, true) ∉ bankEndpointSet ends S := by
    simpa only [bankEndpointSet_mem] using he
  have hba : ends (e, true) ≠ ends (e, false) := by
    intro h
    cases congrArg Prod.snd (ends.injective h)
  have hm := (bankAvailablePartners_mem ends S (ends (e, false)) (ends (e, true))).2
    ⟨hba, hb⟩
  have hc := Finset.card_pos.mpr ⟨_, hm⟩
  rw [bankAvailablePartners_card ends S _ ha] at hc
  exact Nat.cast_pos.mpr hc

def bankCountDenominator (n k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ((n - (2 * i + 1) : ℕ) : ℝ)

theorem bankMatches_mass_exact_count [Fintype V] [DecidableEq V] [DecidableEq E]
    [Nonempty (BankState V)] (ends : E × Bool ↪ V) (S : Finset E) :
    bankMass (bankMatches ends S) = 1 / bankCountDenominator (Fintype.card V) S.card := by
  induction S using Finset.induction_on with
  | empty =>
      have hm : bankMass (bankMatches ends ∅) = bankMass (fun _ => True) :=
        bankMass_congr (fun σ => iff_true_intro (bankMatches_empty ends σ))
      rw [hm, bankMass_univ]
      simp [bankCountDenominator]
  | @insert e S he ih =>
      have hp := bankMatches_step_factor_pos ends S e he
      have hs := bankMatches_mass_step ends S e he
      rw [Finset.card_insert_of_notMem he, bankCountDenominator, Finset.prod_range_succ]
      calc
        bankMass (bankMatches ends (insert e S)) =
            bankMass (bankMatches ends S) /
              ((Fintype.card V - (2 * S.card + 1) : ℕ) : ℝ) := by
          apply (eq_div_iff (ne_of_gt hp)).2
          simpa only [mul_comm] using hs
        _ = (1 / bankCountDenominator (Fintype.card V) S.card) /
              ((Fintype.card V - (2 * S.card + 1) : ℕ) : ℝ) := by rw [ih]
        _ = _ := by rw [div_div]; rfl

theorem bankEndpointSet_rank [Fintype V] (ends : E × Bool ↪ V) (S : Finset E) :
    2 * S.card ≤ Fintype.card V := by
  rw [← bankEndpointSet_card ends S]
  exact Finset.card_le_univ _

theorem bankCountDenominator_eq (n k : ℕ) (hkn : 2 * k ≤ n) :
    bankCountDenominator n k = bankDenominator ((n : ℝ) - 1) k := by
  unfold bankCountDenominator bankDenominator
  apply Finset.prod_congr rfl
  intro i hi
  have hin : 2 * i + 1 ≤ n := by
    have hi' := Finset.mem_range.mp hi
    omega
  rw [Nat.cast_sub hin]
  push_cast
  ring

theorem concrete_uniformBank_inclusions [Fintype V] [DecidableEq V] [DecidableEq E]
    [Nonempty (BankState V)] (ends : E × Bool ↪ V) (S : Finset E) :
    bankMass (bankMatches ends S) =
      1 / bankDenominator ((Fintype.card V : ℝ) - 1) S.card := by
  rw [bankMatches_mass_exact_count, bankCountDenominator_eq _ _ (bankEndpointSet_rank ends S)]

def bankPhysicalSelection [Fintype E] [DecidableEq V] (left right : E → V)
    (σ : BankState V) : Finset E :=
  Finset.univ.filter (fun e => bankPartner σ (left e) = right e)

def targetEndpoint (left right : E → V) (S : Finset E) (x : {e // e ∈ S} × Bool) : V :=
  if x.2 then right x.1.val else left x.1.val

theorem concrete_uniformBank_inclusionMass [Fintype E] [Fintype V]
    [DecidableEq V] [DecidableEq E] [Nonempty (BankState V)]
    (left right : E → V) (S : Finset E)
    (hS : Function.Injective (targetEndpoint left right S)) :
    inclusionMass (uniformBankWeight (V := V)) (bankPhysicalSelection left right) S =
      1 / bankDenominator ((Fintype.card V : ℝ) - 1) S.card := by
  let ends : {e // e ∈ S} × Bool ↪ V := ⟨targetEndpoint left right S, hS⟩
  have hevent : ∀ σ,
      S ⊆ bankPhysicalSelection left right σ ↔
        bankMatches ends Finset.univ σ := by
    intro σ
    constructor
    · intro h e _
      have he := (Finset.mem_filter.mp (h e.property)).2
      exact he
    · intro h e he
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ e, h ⟨e, he⟩ (Finset.mem_univ _)⟩
  have hmass : inclusionMass (uniformBankWeight (V := V))
        (bankPhysicalSelection left right) S = bankMass (bankMatches ends Finset.univ) := by
    unfold inclusionMass bankMass
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hs : S ⊆ bankPhysicalSelection left right σ
    · rw [ite_eq_left hs, ite_eq_left ((hevent σ).1 hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs ((hevent σ).2 h))]
  rw [hmass, concrete_uniformBank_inclusions]
  simp

end PoissonReserve.R019
