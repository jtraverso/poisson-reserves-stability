module

public import PoissonReserve.ConcreteBank
public import PoissonReserve.ConcreteBlockSampler


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {V W B R : Type*}

/-- Transport of actual perfect-matching states across a vertex equivalence. -/
def bankStateEquiv (g : V ≃ W) : BankState V ≃ BankState W where
  toFun σ := ⟨fun w => g (bankPartner σ (g.symm w)), by
    constructor
    · intro w
      simp only [Equiv.symm_apply_apply]
      rw [bankPartner_involutive σ,Equiv.apply_symm_apply]
    · intro w hw
      have hh := congrArg g.symm hw
      simp only [Equiv.symm_apply_apply] at hh
      exact bankPartner_ne σ _ hh⟩
  invFun σ := ⟨fun v => g.symm (bankPartner σ (g v)), by
    constructor
    · intro v
      simp only [Equiv.apply_symm_apply]
      rw [bankPartner_involutive σ,Equiv.symm_apply_apply]
    · intro v hv
      have hh := congrArg g hv
      simp only [Equiv.apply_symm_apply] at hh
      exact bankPartner_ne σ _ hh⟩
  left_inv σ := by
    apply Subtype.ext
    funext v
    simp [bankPartner]
  right_inv σ := by
    apply Subtype.ext
    funext w
    simp [bankPartner]

theorem bankStateEquiv_partner (g : V ≃ W) (σ : BankState V) (v : V) :
    bankPartner (bankStateEquiv g σ) (g v)=g (bankPartner σ v) := by
  change g (bankPartner σ (g.symm (g v)))=g (bankPartner σ v)
  rw [Equiv.symm_apply_apply]

/-- Every finite vertex set with even cardinality has an explicit bank state,
obtained by transporting the paired (Fin n × Bool) state. -/
theorem bankState_nonempty_of_even [Fintype V] (hV : Fintype.card V % 2=0) :
    Nonempty (BankState V) := by
  let n := Fintype.card V/2
  have hc : Fintype.card (Fin n × Bool)=Fintype.card V := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    dsimp [n]
    omega
  let g : (Fin n × Bool) ≃ V := Fintype.equivOfCardEq hc
  exact ⟨bankStateEquiv g (pairedBankState (Fin n))⟩

theorem bankState_nonempty_of_odd_parameter [Fintype V] (d : ℕ)
    (hV : Fintype.card V=d+1) (hodd : d%2=1) : Nonempty (BankState V) :=
  bankState_nonempty_of_even (by omega)

theorem optionBankState_nonempty [Fintype V] (hodd : Fintype.card V%2=1) :
    Nonempty (BankState (Option V)) := by
  apply bankState_nonempty_of_even
  rw [Fintype.card_option]
  omega

/-- Row and private-column vertices remain distinct after adding one dummy. -/
def PhysicalVertexEmbedding.option (emb : PhysicalVertexEmbedding B R V) :
    PhysicalVertexEmbedding B R (Option V) where
  rowVertex := ⟨fun r=>some (emb.rowVertex r),fun _ _ h=>emb.rowVertex.injective (Option.some.inj h)⟩
  columnVertex := ⟨fun p=>some (emb.columnVertex p),fun _ _ h=>emb.columnVertex.injective (Option.some.inj h)⟩
  disjoint r b t h := emb.disjoint r b t (Option.some.inj h)

theorem PhysicalVertexEmbedding.option_row (emb : PhysicalVertexEmbedding B R V) (r : R) :
    emb.option.rowVertex r=some (emb.rowVertex r) := rfl

theorem PhysicalVertexEmbedding.option_column (emb : PhysicalVertexEmbedding B R V) (p : B×Bool) :
    emb.option.columnVertex p=some (emb.columnVertex p) := rfl

/-- The odd parameter of the original bank: m for odd m, and m-1 for even m. -/
def physicalBankParameter (m : ℕ) : ℕ := if m%2=1 then m else m-1

theorem physicalBankParameter_odd (m : ℕ) (hm : 1≤m) : physicalBankParameter m%2=1 := by
  unfold physicalBankParameter
  split_ifs <;> omega

theorem physicalBankParameter_even (m : ℕ) (heven : m%2=0) : physicalBankParameter m=m-1 := by
  simp [physicalBankParameter,show ¬m%2=1 by omega]

theorem physicalBankParameter_odd_size (m : ℕ) (hodd : m%2=1) : physicalBankParameter m=m := by
  simp [physicalBankParameter,hodd]

theorem physicalBankParameter_lower (m : ℕ) (hm : 5≤m) : 5≤physicalBankParameter m := by
  unfold physicalBankParameter
  split_ifs <;> omega

variable [Fintype V] [Fintype W]

theorem uniformBankWeight_equiv (g : V ≃ W) (σ : BankState V) :
    uniformBankWeight (bankStateEquiv g σ)=uniformBankWeight σ := by
  unfold uniformBankWeight
  rw [Fintype.card_congr (bankStateEquiv g)]

theorem uniformBankWeight_probability_of_even (hV : Fintype.card V%2=0) :
    probabilityWeights (uniformBankWeight (V:=V)) := by
  have : Nonempty (BankState V) := bankState_nonempty_of_even hV
  exact uniformBankWeight_probability

end PoissonReserve.R019
