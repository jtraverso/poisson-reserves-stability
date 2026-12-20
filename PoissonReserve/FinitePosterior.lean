module

public import PoissonReserve.FiniteLaw
public import Mathlib.Tactic.FieldSimp

/-!
# Exact finite posterior transport

An observed finite sample is preserved while a new latent representation is
sampled using only its observation. Zero-mass fibres have posterior weight
zero; they receive zero incoming mass, so the transported law is normalized.
The concrete matching construction is a separate instantiation obligation.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve

open scoped BigOperators

variable {Ω Λ P : Type*} [Fintype Ω] [Fintype Λ] [Fintype P] [DecidableEq P]

def observationMass (μ : Ω → ℝ) (f : Ω → P) (p : P) : ℝ :=
  ∑ ω, if f ω = p then μ ω else 0

def finitePosteriorWeight (μ : Λ → ℝ) (f : Λ → P) (p : P) (l : Λ) : ℝ :=
  if f l = p then μ l / observationMass μ f p else 0

def posteriorTransportWeight (σ : Ω → ℝ) (g : Ω → P)
    (μ : Λ → ℝ) (f : Λ → P) (z : Ω × Λ) : ℝ :=
  σ z.1 * finitePosteriorWeight μ f (g z.1) z.2

omit [Fintype P] in
theorem observationMass_nonneg (μ : Ω → ℝ) (f : Ω → P)
    (hμ : ∀ ω, 0 ≤ μ ω) (p : P) : 0 ≤ observationMass μ f p := by
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact hμ ω
  · exact le_rfl

omit [Fintype P] in
theorem weight_le_observationMass (μ : Ω → ℝ) (f : Ω → P)
    (hμ : ∀ ω, 0 ≤ μ ω) (ω : Ω) : μ ω ≤ observationMass μ f (f ω) := by
  have h := Finset.single_le_sum
    (fun x (_ : x ∈ (Finset.univ : Finset Ω)) =>
      show 0 ≤ (if f x = f ω then μ x else 0) from by
        split_ifs
        · exact hμ x
        · exact le_rfl)
    (Finset.mem_univ ω)
  simpa [observationMass] using h

omit [Fintype P] in
theorem weight_zero_of_observationMass_zero (μ : Ω → ℝ) (f : Ω → P)
    (hμ : ∀ ω, 0 ≤ μ ω) (ω : Ω)
    (hzero : observationMass μ f (f ω) = 0) : μ ω = 0 := by
  exact le_antisymm (by simpa only [hzero] using weight_le_observationMass μ f hμ ω)
    (hμ ω)

theorem observationMass_sum (μ : Ω → ℝ) (f : Ω → P) :
    ∑ p, observationMass μ f p = ∑ ω, μ ω := by
  unfold observationMass
  rw [Finset.sum_comm]
  simp

theorem probabilityWeights_observationMass (μ : Ω → ℝ) (f : Ω → P)
    (hμ : probabilityWeights μ) : probabilityWeights (observationMass μ f) := by
  exact ⟨observationMass_nonneg μ f hμ.1, by rw [observationMass_sum, hμ.2]⟩

theorem observationMass_weighted_sum (μ : Ω → ℝ) (f : Ω → P) (h : P → ℝ) :
    ∑ ω, μ ω * h (f ω) = ∑ p, observationMass μ f p * h p := by
  unfold observationMass
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

omit [Fintype P] in
theorem finitePosteriorWeight_nonneg (μ : Λ → ℝ) (f : Λ → P)
    (hμ : ∀ l, 0 ≤ μ l) (p : P) (l : Λ) :
    0 ≤ finitePosteriorWeight μ f p l := by
  unfold finitePosteriorWeight
  split_ifs
  · exact div_nonneg (hμ l) (observationMass_nonneg μ f hμ p)
  · exact le_rfl

omit [Fintype P] in
theorem finitePosteriorWeight_eq_ratio (μ : Λ → ℝ) (f : Λ → P)
    (p : P) (l : Λ) : finitePosteriorWeight μ f p l =
      (if f l = p then μ l else 0) / observationMass μ f p := by
  by_cases h : f l = p <;> simp [finitePosteriorWeight, h]

omit [Fintype P] in
theorem finitePosteriorWeight_sum (μ : Λ → ℝ) (f : Λ → P)
    (p : P) (hp : observationMass μ f p ≠ 0) :
    ∑ l, finitePosteriorWeight μ f p l = 1 := by
  simp only [finitePosteriorWeight_eq_ratio, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hp

omit [Fintype P] in
theorem finitePosteriorWeight_zero_fibre (μ : Λ → ℝ) (f : Λ → P)
    (p : P) (hp : observationMass μ f p = 0) (l : Λ) :
    finitePosteriorWeight μ f p l = 0 := by
  simp [finitePosteriorWeight, hp]

omit [Fintype P] in
theorem observationMass_mul_posterior (μ : Λ → ℝ) (f : Λ → P)
    (hμ : ∀ l, 0 ≤ μ l) (p : P) (l : Λ) :
    observationMass μ f p * finitePosteriorWeight μ f p l =
      if f l = p then μ l else 0 := by
  by_cases hf : f l = p
  · by_cases hp : observationMass μ f p = 0
    · have hl : μ l = 0 := weight_zero_of_observationMass_zero μ f hμ l
        (by simpa only [hf] using hp)
      simp [finitePosteriorWeight, hf, hp, hl]
    · simp only [finitePosteriorWeight, ite_eq_left hf]
      field_simp
  · simp [finitePosteriorWeight, hf]

omit [Fintype P] in
omit [Fintype Ω] in
theorem posteriorTransportWeight_nonneg (σ : Ω → ℝ) (g : Ω → P)
    (μ : Λ → ℝ) (f : Λ → P) (hσ : ∀ ω, 0 ≤ σ ω) (hμ : ∀ l, 0 ≤ μ l)
    (z : Ω × Λ) : 0 ≤ posteriorTransportWeight σ g μ f z := by
  exact mul_nonneg (hσ z.1) (finitePosteriorWeight_nonneg μ f hμ _ _)

omit [Fintype P] in
theorem posteriorTransport_input_marginal (σ : Ω → ℝ) (g : Ω → P)
    (μ : Λ → ℝ) (f : Λ → P) (hσ : ∀ ω, 0 ≤ σ ω)
    (hobs : ∀ p, observationMass σ g p = observationMass μ f p) (ω : Ω) :
    ∑ l, posteriorTransportWeight σ g μ f (ω, l) = σ ω := by
  by_cases hp : observationMass μ f (g ω) = 0
  · have hs : σ ω = 0 := weight_zero_of_observationMass_zero σ g hσ ω
      (by rw [hobs, hp])
    simp [posteriorTransportWeight, hs]
  · simp only [posteriorTransportWeight, ← Finset.mul_sum,
      finitePosteriorWeight_sum μ f (g ω) hp, mul_one]

theorem posteriorTransport_latent_marginal (σ : Ω → ℝ) (g : Ω → P)
    (μ : Λ → ℝ) (f : Λ → P) (hμ : ∀ l, 0 ≤ μ l)
    (hobs : ∀ p, observationMass σ g p = observationMass μ f p) (l : Λ) :
    ∑ ω, posteriorTransportWeight σ g μ f (ω, l) = μ l := by
  unfold posteriorTransportWeight
  rw [observationMass_weighted_sum σ g (fun p => finitePosteriorWeight μ f p l)]
  simp_rw [hobs, observationMass_mul_posterior μ f hμ]
  simp

omit [Fintype P] in
theorem probabilityWeights_posteriorTransport (σ : Ω → ℝ) (g : Ω → P)
    (μ : Λ → ℝ) (f : Λ → P) (hσ : probabilityWeights σ)
    (hμ : ∀ l, 0 ≤ μ l)
    (hobs : ∀ p, observationMass σ g p = observationMass μ f p) :
    probabilityWeights (posteriorTransportWeight σ g μ f) := by
  constructor
  · exact posteriorTransportWeight_nonneg σ g μ f hσ.1 hμ
  · rw [Fintype.sum_prod_type]
    simp_rw [posteriorTransport_input_marginal σ g μ f hσ.1 hobs]
    exact hσ.2

omit [Fintype P] in
omit [Fintype Ω] in
theorem posteriorTransport_observation_support (σ : Ω → ℝ) (g : Ω → P)
    (μ : Λ → ℝ) (f : Λ → P) (ω : Ω) (l : Λ)
    (hz : posteriorTransportWeight σ g μ f (ω, l) ≠ 0) : f l = g ω := by
  by_contra h
  exact hz (by simp [posteriorTransportWeight, finitePosteriorWeight, h])

omit [Fintype P] in
theorem posteriorTransport_input_expectation (σ : Ω → ℝ) (g : Ω → P)
    (μ : Λ → ℝ) (f : Λ → P) (hσ : ∀ ω, 0 ≤ σ ω)
    (hobs : ∀ p, observationMass σ g p = observationMass μ f p) (a : Ω → ℝ) :
    ∑ z, posteriorTransportWeight σ g μ f z * a z.1 = ∑ ω, σ ω * a ω := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, posteriorTransport_input_marginal σ g μ f hσ hobs]

theorem posteriorTransport_latent_expectation (σ : Ω → ℝ) (g : Ω → P)
    (μ : Λ → ℝ) (f : Λ → P) (hμ : ∀ l, 0 ≤ μ l)
    (hobs : ∀ p, observationMass σ g p = observationMass μ f p) (a : Λ → ℝ) :
    ∑ z, posteriorTransportWeight σ g μ f z * a z.2 = ∑ l, μ l * a l := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, posteriorTransport_latent_marginal σ g μ f hμ hobs]

theorem posteriorTransport_observation_latent_expectation
    (σ : Ω → ℝ) (g : Ω → P) (μ : Λ → ℝ) (f : Λ → P)
    (hμ : ∀ l, 0 ≤ μ l)
    (hobs : ∀ p, observationMass σ g p = observationMass μ f p)
    (a : P → Λ → ℝ) :
    ∑ z, posteriorTransportWeight σ g μ f z * a (g z.1) z.2 =
      ∑ l, μ l * a (f l) l := by
  calc
    _ = ∑ z, posteriorTransportWeight σ g μ f z * a (f z.2) z.2 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : posteriorTransportWeight σ g μ f z = 0
      · simp [hz]
      · rw [posteriorTransport_observation_support σ g μ f z.1 z.2 hz]
    _ = _ := posteriorTransport_latent_expectation σ g μ f hμ hobs (fun l => a (f l) l)

omit [Fintype P] in
theorem posteriorTransport_marked_expectation {T : Type*}
    (σ : Ω → ℝ) (g : Ω → P) (μ : Λ → ℝ) (f : Λ → P)
    (hσ : ∀ ω, 0 ≤ σ ω)
    (hobs : ∀ p, observationMass σ g p = observationMass μ f p)
    (mark : Ω → T) (a : T → P → ℝ) :
    ∑ z, posteriorTransportWeight σ g μ f z * a (mark z.1) (g z.1) =
      ∑ ω, σ ω * a (mark ω) (g ω) := by
  exact posteriorTransport_input_expectation σ g μ f hσ hobs
    (fun ω => a (mark ω) (g ω))

theorem posteriorTransport_centered_expectation
    (σ : Ω → ℝ) (g : Ω → P) (μ : Λ → ℝ) (f : Λ → P)
    (w : Ω → ℝ)
    (hw : ∀ p, observationMass (fun ω => σ ω * w ω) g p = 0)
    (a : P → Λ → ℝ) :
    ∑ z, posteriorTransportWeight σ g μ f z * w z.1 * a (g z.1) z.2 = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  calc
    _ = ∑ ω, (σ ω * w ω) *
        (finitePosteriorWeight μ f (g ω) l * a (g ω) l) := by
      apply Finset.sum_congr rfl
      intro ω _
      unfold posteriorTransportWeight
      ring
    _ = ∑ p, observationMass (fun ω => σ ω * w ω) g p *
        (finitePosteriorWeight μ f p l * a p l) :=
      observationMass_weighted_sum (fun ω => σ ω * w ω) g
        (fun p => finitePosteriorWeight μ f p l * a p l)
    _ = 0 := by simp [hw]

omit [Fintype P] in
theorem observationMass_centering (σ : Ω → ℝ) (g : Ω → P)
    (w : Ω → ℝ) (c : P → ℝ) (p : P) :
    observationMass (fun ω => σ ω * (w ω - c (g ω))) g p =
      observationMass (fun ω => σ ω * w ω) g p - c p * observationMass σ g p := by
  unfold observationMass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : g ω = p
  · simp only [h, ite_true]
    ring
  · simp [h]

theorem posteriorTransport_conditional_balance
    (σ : Ω → ℝ) (g : Ω → P) (μ : Λ → ℝ) (f : Λ → P)
    (w : Ω → ℝ) (c : P → ℝ)
    (hw : ∀ p, observationMass (fun ω => σ ω * w ω) g p =
      c p * observationMass σ g p)
    (a : P → Λ → ℝ) :
    ∑ z, posteriorTransportWeight σ g μ f z * w z.1 * a (g z.1) z.2 =
      ∑ z, posteriorTransportWeight σ g μ f z * c (g z.1) * a (g z.1) z.2 := by
  have hzero := posteriorTransport_centered_expectation σ g μ f
    (fun ω => w ω - c (g ω))
    (fun p => by rw [observationMass_centering, hw, sub_self]) a
  have heq : (∑ z, posteriorTransportWeight σ g μ f z * w z.1 * a (g z.1) z.2) -
      (∑ z, posteriorTransportWeight σ g μ f z * c (g z.1) * a (g z.1) z.2) = 0 := by
    rw [← Finset.sum_sub_distrib]
    convert hzero using 1
    apply Finset.sum_congr rfl
    intro z _
    ring
  exact sub_eq_zero.mp heq

omit [Fintype P] in
theorem posteriorTransport_observation_mass
    (σ : Ω → ℝ) (g : Ω → P) (μ : Λ → ℝ) (f : Λ → P)
    (hσ : ∀ ω, 0 ≤ σ ω)
    (hobs : ∀ p, observationMass σ g p = observationMass μ f p) (p : P) :
    observationMass (posteriorTransportWeight σ g μ f) (fun z => g z.1) p =
      observationMass σ g p := by
  unfold observationMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hg : g ω = p
  · simpa only [ite_eq_left hg] using
      posteriorTransport_input_marginal σ g μ f hσ hobs ω
  · simp [hg]

omit [Fintype P] in
theorem posteriorTransport_conditional_factorization
    (σ : Ω → ℝ) (g : Ω → P) (μ : Λ → ℝ) (f : Λ → P)
    (hσ : ∀ ω, 0 ≤ σ ω)
    (hobs : ∀ p, observationMass σ g p = observationMass μ f p)
    (p : P) (ω : Ω) (l : Λ) :
    finitePosteriorWeight (posteriorTransportWeight σ g μ f)
        (fun z => g z.1) p (ω, l) =
      finitePosteriorWeight σ g p ω * finitePosteriorWeight μ f p l := by
  unfold finitePosteriorWeight
  rw [posteriorTransport_observation_mass σ g μ f hσ hobs p]
  by_cases hg : g ω = p
  · simp only [ite_eq_left hg]
    unfold posteriorTransportWeight finitePosteriorWeight
    rw [hg]
    ring
  · simp [hg]

end PoissonReserve
