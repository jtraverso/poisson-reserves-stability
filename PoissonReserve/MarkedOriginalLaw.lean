module

public import PoissonReserve.MarkedReorientation

/-!
The prescribed bank-first sampler: draw the unmarked owners independently of
an actual uniform bank, then draw independent uniform allowed column completions.
Its explicit pushforward equals the completion-density law used by the path.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

abbrev MarkedOriginalSample (B R V : Type*) :=
  MarkedAuxiliary B R × (BankState V × (B → Bool))

variable {E B R V : Type*}

def markedOriginalOutput (ω : MarkedOriginalSample B R V) : MarkedBankSample B R V :=
  (markedReorient ω.2.2 ω.1, ω.2.1)

def markedOriginalEquiv : MarkedOriginalSample B R V ≃ MarkedBankSample B R V × (B → Bool) where
  toFun ω := (markedOriginalOutput ω, ω.2.2)
  invFun y := (markedReorient y.2 y.1.1, (y.1.2,y.2))
  left_inv ω := by
    rcases ω with ⟨θ,σ,z⟩
    change (markedReorient z (markedReorient z θ), (σ,z)) = (θ,(σ,z))
    rw [markedReorient_involutive z θ]
  right_inv y := by
    rcases y with ⟨⟨θ,σ⟩,z⟩
    change ((markedReorient z (markedReorient z θ),σ),z) = ((θ,σ),z)
    rw [markedReorient_involutive z θ]

variable [Fintype B] [Fintype R] [Fintype V]

def markedOriginalWeight (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (ω : MarkedOriginalSample B R V) : ℝ :=
  markedAuxiliaryWeight ω.1 * completionJointWeight (markedOwnedColumnData net emb ω.1) ω.2

theorem markedOriginalWeight_factor (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (θ : MarkedAuxiliary B R)
    (σ : BankState V) (z : B → Bool) :
    markedOriginalWeight net emb (θ,(σ,z)) = (1/2 : ℝ)^Fintype.card B *
      markedJointWeight net emb (markedReorient z θ,σ) := by
  unfold markedOriginalWeight completionJointWeight markedJointWeight markedBankWeight completionDensity
  simp_rw [orientationCompletionWeight_reorient]
  rw [Finset.prod_div_distrib, markedAuxiliaryWeight_reorient]
  simp only [Finset.prod_const, Finset.card_univ, div_eq_mul_inv, one_mul]
  ring_nf
  norm_num

theorem markedOriginalWeight_independent_bank [DecidableEq B]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (θ : MarkedAuxiliary B R) (σ : BankState V) :
    (∑ z : B → Bool, markedOriginalWeight net emb (θ,(σ,z))) =
      markedAuxiliaryWeight θ * uniformBankWeight σ := by
  simp only [markedOriginalWeight, ← Finset.mul_sum]
  rw [completionJointWeight_bank_marginal]

theorem markedOriginalWeight_probability [DecidableEq B] [DecidableEq R]
    [Nonempty (BankState V)]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V) :
    probabilityWeights (markedOriginalWeight net emb) :=
  dependentProduct_probability markedAuxiliaryWeight _ markedAuxiliaryWeight_probability
    (fun θ => completionJointWeight_probability (markedOwnedColumnData net emb θ))

omit [Fintype R] [Fintype V] in
theorem binary_orientation_card_factor [DecidableEq B] :
    (Fintype.card (B → Bool) : ℝ) * (1/2 : ℝ)^Fintype.card B = 1 := by
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

theorem markedOriginal_output_mass [DecidableEq B] [DecidableEq R] [DecidableEq V]
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (x : MarkedBankSample B R V) :
    observationMass (markedOriginalWeight net emb) markedOriginalOutput x = markedJointWeight net emb x := by
  classical
  let c : ℝ := (1/2)^Fintype.card B
  let f := fun y : MarkedBankSample B R V × (B → Bool) =>
    if y.1=x then c * markedJointWeight net emb y.1 else 0
  have he := (markedOriginalEquiv (B := B) (R := R) (V := V)).sum_comp f
  calc
    _ = ∑ ω : MarkedOriginalSample B R V, f (markedOriginalEquiv ω) := by
      unfold observationMass
      apply Finset.sum_congr rfl
      intro ω _
      rcases ω with ⟨θ,σ,z⟩
      dsimp [f,markedOriginalEquiv]
      rw [markedOriginalWeight_factor]
      rfl
    _ = ∑ y : MarkedBankSample B R V × (B → Bool), f y := he
    _ = (Fintype.card (B → Bool) : ℝ) * c * markedJointWeight net emb x := by
      rw [Fintype.sum_prod_type]
      simp only [f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    _ = _ := by rw [binary_orientation_card_factor]; simp

omit [Fintype B] [Fintype R] [Fintype V] in
theorem markedOriginal_preserves_owners (net : CompletePhysicalIncidence E B R)
    (ω : MarkedOriginalSample B R V) (i : B) (r : R) :
    markedOwnsRow net (markedOriginalOutput ω).1 i r ↔ markedOwnsRow net ω.1 i r :=
  markedOwnsRow_reorient net ω.1 ω.2.2 i r

end PoissonReserve.R019
