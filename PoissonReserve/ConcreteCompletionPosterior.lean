module

public import PoissonReserve.BankMixedMoments
public import PoissonReserve.RedirectionLaw

/-! The bank-preserving completion sampler and its exact posterior density. -/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {B V : Type*} (D : OwnedColumnData B V)

theorem completionKappa_le_two (i : B) (σ : BankState V) :
    completionKappa D i σ ≤ 2 := by
  classical
  unfold completionKappa
  split_ifs <;> norm_num

theorem orientationCompletionWeight_true (i : B) (σ : BankState V) :
    orientationCompletionWeight D i σ true = (2 - completionKappa D i σ) / 2 := by
  classical
  have hg := completionGood_not_bad D i σ
  by_cases hgood : completionGood D i σ
  · have hbad := hg hgood
    norm_num [orientationCompletionWeight, orientationAllowed, completionKappa,
      hgood, hbad, Finset.filter_insert, Finset.filter_singleton, Finset.filter_empty]
  · by_cases hbad : completionBad D i σ <;>
      norm_num [orientationCompletionWeight, orientationAllowed, completionKappa,
        hgood, hbad, Finset.filter_insert, Finset.filter_singleton, Finset.filter_empty]

theorem orientationCompletionWeight_probability (i : B) (σ : BankState V) :
    probabilityWeights (orientationCompletionWeight D i σ) := by
  constructor
  · intro b
    cases b
    · rw [orientationCompletionWeight_false]
      exact div_nonneg (completionKappa_nonneg D i σ) (by norm_num)
    · rw [orientationCompletionWeight_true]
      exact div_nonneg (sub_nonneg.mpr (completionKappa_le_two D i σ)) (by norm_num)
  · simp only [Fintype.sum_bool, orientationCompletionWeight_false,
      orientationCompletionWeight_true]
    ring

def orientedCompletionKappa (z : B → Bool) (i : B) (σ : BankState V) : ℝ :=
  if z i then 2 - completionKappa D i σ else completionKappa D i σ

theorem orientationCompletionWeight_eq (z : B → Bool) (i : B) (σ : BankState V) :
    orientationCompletionWeight D i σ (z i) = orientedCompletionKappa D z i σ / 2 := by
  cases hz : z i
  · simp only [orientedCompletionKappa, hz, Bool.false_eq_true, ite_false]
    exact orientationCompletionWeight_false D i σ
  · simp only [orientedCompletionKappa, hz, ite_true]
    exact orientationCompletionWeight_true D i σ

theorem orientedCompletionKappa_nonneg (z : B → Bool) (i : B) (σ : BankState V) :
    0 ≤ orientedCompletionKappa D z i σ := by
  unfold orientedCompletionKappa
  split_ifs
  · exact sub_nonneg.mpr (completionKappa_le_two D i σ)
  · exact completionKappa_nonneg D i σ

theorem orientedCompletionKappa_swap_sum [DecidableEq V] (z : B → Bool) (i : B)
    (σ : BankState V) :
    orientedCompletionKappa D z i σ +
      orientedCompletionKappa D z i (bankRelabel (completionColumnSwap D i) σ) = 2 := by
  have h := completionKappa_swap_sum D i σ
  unfold orientedCompletionKappa
  split_ifs <;> linarith

theorem orientedCompletionKappa_swap_other [DecidableEq V] (z : B → Bool) (i j : B)
    (hij : i ≠ j) (σ : BankState V) :
    orientedCompletionKappa D z j (bankRelabel (completionColumnSwap D i) σ) =
      orientedCompletionKappa D z j σ := by
  simp only [orientedCompletionKappa, completionKappa_swap_other D i j hij σ]

theorem orientedCompletionDensity_normalized [Fintype V] [DecidableEq V] [DecidableEq B]
    [Nonempty (BankState V)] (S : Finset B) (z : B → Bool) :
    finiteAverage (fun σ => ∏ i ∈ S, orientedCompletionKappa D z i σ) = 1 := by
  have h := finiteAverage_cancel_product (fun i => bankRelabel (completionColumnSwap D i))
    (orientedCompletionKappa D z) S (fun _ => 1) (by intros; rfl)
    (fun i _ => orientedCompletionKappa_swap_sum D z i)
    (fun i _ j _ hij => orientedCompletionKappa_swap_other D z i j hij)
  simpa only [one_mul, finiteAverage_one] using h

def completionJointWeight [Fintype B] [Fintype V]
    (ω : BankState V × (B → Bool)) : ℝ :=
  uniformBankWeight ω.1 * ∏ i, orientationCompletionWeight D i ω.1 (ω.2 i)

theorem completionJointWeight_bank_marginal [Fintype B] [DecidableEq B] [Fintype V]
    (σ : BankState V) :
    (∑ z : B → Bool, completionJointWeight D (σ, z)) = uniformBankWeight σ := by
  simp only [completionJointWeight, ← Finset.mul_sum]
  have h := (productChoiceWeight_probability
    (fun i => orientationCompletionWeight D i σ)
    (fun i => orientationCompletionWeight_probability D i σ)).2
  change uniformBankWeight σ *
    (∑ z, productChoiceWeight (fun i => orientationCompletionWeight D i σ) z) = _
  rw [h, mul_one]

theorem completionJointWeight_probability [Fintype B] [DecidableEq B] [Fintype V]
    [Nonempty (BankState V)] : probabilityWeights (completionJointWeight D) := by
  constructor
  · intro ω
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.prod_nonneg (fun i _ => (orientationCompletionWeight_probability D i ω.1).1 _))
  · rw [Fintype.sum_prod_type]
    simp_rw [completionJointWeight_bank_marginal]
    exact uniformBankWeight_probability.2

theorem completionJointWeight_factor [Fintype B] [Fintype V]
    (σ : BankState V) (z : B → Bool) :
    completionJointWeight D (σ, z) = (1 / 2 : ℝ) ^ Fintype.card B *
      (uniformBankWeight σ * ∏ i, orientedCompletionKappa D z i σ) := by
  unfold completionJointWeight
  simp_rw [orientationCompletionWeight_eq D z]
  rw [Finset.prod_div_distrib]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem completionJointWeight_orientation_marginal [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Nonempty (BankState V)] (z : B → Bool) :
    (∑ σ, completionJointWeight D (σ, z)) = (1 / 2 : ℝ) ^ Fintype.card B := by
  simp_rw [completionJointWeight_factor]
  rw [← Finset.mul_sum]
  have hn : (∑ σ, uniformBankWeight σ * ∏ i, orientedCompletionKappa D z i σ) = 1 := by
    simp only [uniformBankWeight, ← Finset.mul_sum]
    exact orientedCompletionDensity_normalized D Finset.univ z
  rw [hn, mul_one]

theorem completionJointWeight_observationMass [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Nonempty (BankState V)] (z : B → Bool) :
    observationMass (completionJointWeight D) Prod.snd z = (1 / 2 : ℝ) ^ Fintype.card B := by
  classical
  unfold observationMass
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact completionJointWeight_orientation_marginal D z

theorem concrete_completion_posterior [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Nonempty (BankState V)] (z : B → Bool) (σ : BankState V) :
    finitePosteriorWeight (completionJointWeight D) Prod.snd z (σ, z) =
      uniformBankWeight σ * ∏ i, orientedCompletionKappa D z i σ := by
  classical
  rw [finitePosteriorWeight, ite_eq_left rfl, completionJointWeight_observationMass,
    completionJointWeight_factor]
  have hu : ((1 / 2 : ℝ) ^ Fintype.card B) ≠ 0 := ne_of_gt (pow_pos (by norm_num) _)
  field_simp

end PoissonReserve.R019
