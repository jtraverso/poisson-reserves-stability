module

public import PoissonReserve.Paper1.CreditContraction
public import PoissonReserve.Paper1.AdaptiveCredit
public import PoissonReserve.Paper1.SupportReduction
public import PoissonReserve.RedirectionFactorization

/-!
# P3: from capacities of a majorant tensor to `AuxiliaryBound`

A majorant array may change pairs and higher inclusions, but keeps the empty value and the
singletons; hence it keeps the auxiliary intensity. Supplying capacities (or credit states) for
it on each compatible support yields the hypothesis consumed by P2.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

/-- A positive majorant of `q₀` with the same empty value and singletons. -/
structure Majorant {S : Type*} [DecidableEq S] (q₀ q : Finset S → ℝ) : Prop where
  pos : ∀ A, 0 < q A
  le : ∀ A, q₀ A ≤ q A
  empty : q ∅ = 1
  single : ∀ e, q {e} = q₀ {e}

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- The auxiliary array itself is an admissible majorant. -/
theorem Majorant.self {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
    (net : RedirectionIncidence E B) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Majorant (redirectionInclusion net u) (redirectionInclusion net u) :=
  ⟨redirectionInclusion_positive net u h0, fun _ => le_rfl, redirectionInclusion_empty net u h0 h1,
    fun _ => rfl⟩

/-- **P3, uniform form.** On each compatible support choose a majorant and capacities whose
product is at most `U`. -/
theorem auxiliary_of_capacities (net : PhysicalIncidence E B R) (u : ℝ) (h0 : 0 ≤ u) (j : ℕ)
    (hj : 1 ≤ j) (U : ℝ)
    (h : ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S),
      ∃ (q : Finset S → ℝ) (K : ℕ → ℝ),
        Majorant (redirectionInclusion (restrictIncidence net S hS) u) q ∧
        (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧
        (∀ A : Finset S, A.card + 2 ≤ j → Capacity q A (K A.card)) ∧ uniformProduct K j 0 ≤ U) :
    AuxiliaryBound net u j U := by
  intro S hS b hb
  obtain ⟨q, K, hq, hK, hcap, hU⟩ := h S hS
  have h1 := uniform_contraction q hq.pos hq.empty j hj K hK hcap b hb
  have hs : (∑ e, b e * q {e}) = (3 + u) / 18 * ∑ e, b e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by
      rw [hq.single, redirectionInclusion_singleton]; ring
  rw [hs] at h1
  have hb0 : 0 ≤ ∑ e, b e := Finset.sum_nonneg fun e _ => hb e
  exact (mul_le_mul_of_nonneg_left (arrayCoefficient_mono _ q hq.le b hb j)
    (Nat.cast_nonneg _)).trans (h1.trans (mul_le_mul_of_nonneg_left hU (by positivity)))

/-- **P3, credit form.** The same with states carrying private-pin and depth credit. -/
theorem auxiliary_of_credits (net : PhysicalIncidence E B R) (u : ℝ) (h0 : 0 ≤ u) (j : ℕ)
    (hj : 1 ≤ j) (U : ℝ)
    (h : ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S),
      ∃ (q : Finset S → ℝ) (P : Finset S) (K β α : ℕ → ℝ),
        Majorant (redirectionInclusion (restrictIncidence net S hS) u) q ∧
        (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧ β (j - 1) = 0 ∧ α (j - 1) = 0 ∧
        (∀ A : Finset S, A.card + 2 ≤ j → CreditState q P K β α j A) ∧
        uniformProduct K j 0 * Real.exp (-α 0) ≤ U) :
    AuxiliaryBound net u j U := by
  intro S hS b hb
  obtain ⟨q, P, K, β, α, hq, hK, hβ, hα, hst, hU⟩ := h S hS
  have h1 := credit_contraction q hq.pos hq.empty P K β α j hj hβ hα hst hK b hb
  have hs : (∑ e, b e * q {e}) = (3 + u) / 18 * ∑ e, b e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by
      rw [hq.single, redirectionInclusion_singleton]; ring
  rw [hs] at h1
  have hb0 : 0 ≤ ∑ e, b e := Finset.sum_nonneg fun e _ => hb e
  exact (mul_le_mul_of_nonneg_left (arrayCoefficient_mono _ q hq.le b hb j)
    (Nat.cast_nonneg _)).trans (h1.trans (mul_le_mul_of_nonneg_left hU (by positivity)))

/-- `auxiliary_of_credits` with curved credit states. -/
theorem auxiliary_of_creditsC (net : PhysicalIncidence E B R) (u : ℝ) (h0 : 0 ≤ u) (j : ℕ)
    (hj : 1 ≤ j) (U : ℝ)
    (h : ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S),
      ∃ (q : Finset S → ℝ) (P : Finset S) (K β α : ℕ → ℝ),
        Majorant (redirectionInclusion (restrictIncidence net S hS) u) q ∧
        (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧ β (j - 1) = 0 ∧ α (j - 1) = 0 ∧
        (∀ A : Finset S, A.card + 2 ≤ j → CreditStateC q P K β α j A) ∧
        uniformProduct K j 0 * Real.exp (-α 0) ≤ U) :
    AuxiliaryBound net u j U := by
  intro S hS b hb
  obtain ⟨q, P, K, β, α, hq, hK, hβ, hα, hst, hU⟩ := h S hS
  have h1 := credit_contractionC q hq.pos hq.empty P K β α j hj hβ hα hst hK b hb
  have hs : (∑ e, b e * q {e}) = (3 + u) / 18 * ∑ e, b e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by
      rw [hq.single, redirectionInclusion_singleton]; ring
  rw [hs] at h1
  have hb0 : 0 ≤ ∑ e, b e := Finset.sum_nonneg fun e _ => hb e
  exact (mul_le_mul_of_nonneg_left (arrayCoefficient_mono _ q hq.le b hb j)
    (Nat.cast_nonneg _)).trans (h1.trans (mul_le_mul_of_nonneg_left hU (by positivity)))

end PoissonReserve.Paper1
