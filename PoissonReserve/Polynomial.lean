module

public import PoissonReserve.Core

/-!
# Squarefree compatible-set polynomials

The explicit affine-conflict interface from `Core` is established here for
arbitrary finite real linear combinations of squarefree monomials whose sets
are compatible. Coefficients need not be nonnegative. Specializing the index
type to graph edges and compatibility to vertex disjointness gives the
algebraic compression step for matching polynomials; the probabilistic
identification of the coefficient formula remains a separate obligation.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

def monomial (s : Finset ι) (x : ι → ℝ) : ℝ := ∏ k ∈ s, x k

def compatibleSet (R : ι → ι → Prop) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j

theorem monomial_factor (s : Finset ι) (x : ι → ℝ) {i : ι} (hi : i ∈ s) :
    monomial s x = x i * monomial (s.erase i) x := by
  exact (Finset.mul_prod_erase s x hi).symm

theorem monomial_merge_receiver (s : Finset ι) (x : ι → ℝ) {i j : ι}
    (hij : i ≠ j) (hi : i ∈ s) (hj : j ∉ s) :
    monomial s (merge x i j) = (x i + x j) * monomial (s.erase i) x := by
  rw [monomial_factor s (merge x i j) hi, merge_at_left x hij]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := Finset.mem_erase.mp hk
  exact merge_away x hk'.1 (fun h => hj (h ▸ hk'.2))

theorem monomial_merge_discarded (s : Finset ι) (x : ι → ℝ) {i j : ι}
    (hij : i ≠ j) (hj : j ∈ s) : monomial s (merge x i j) = 0 := by
  rw [monomial_factor s (merge x i j) hj, merge_at_right x hij, zero_mul]

theorem monomial_merge_away (s : Finset ι) (x : ι → ℝ) {i j : ι}
    (hi : i ∉ s) (hj : j ∉ s) : monomial s (merge x i j) = monomial s x := by
  apply Finset.prod_congr rfl
  intro k hk
  exact merge_away x (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk))

theorem affineConflict_monomial {R : ι → ι → Prop} (s : Finset ι)
    (hs : compatibleSet R s) : AffineConflict (monomial s) R := by
  intro x i j hij hR
  by_cases hi : i ∈ s
  · have hj : j ∉ s := fun hj => hR (hs i hi j hj hij)
    refine ⟨monomial (s.erase i) x, 0, 0, ?_, ?_, ?_⟩
    · rw [monomial_factor s x hi]
      ring
    · rw [monomial_merge_receiver s x hij hi hj]
      ring
    · rw [monomial_merge_discarded s x (Ne.symm hij) hi]
      ring
  · by_cases hj : j ∈ s
    · refine ⟨0, monomial (s.erase j) x, 0, ?_, ?_, ?_⟩
      · rw [monomial_factor s x hj]
        ring
      · rw [monomial_merge_discarded s x hij hj]
        ring
      · rw [monomial_merge_receiver s x (Ne.symm hij) hj hi]
        ring
    · refine ⟨0, 0, monomial s x, ?_, ?_, ?_⟩
      · ring
      · rw [monomial_merge_away s x hi hj]
        ring
      · rw [monomial_merge_away s x hj hi]
        ring

theorem affineConflict_zero (R : ι → ι → Prop) :
    AffineConflict (fun _ => (0 : ℝ)) R := by
  intro x i j hij hR
  exact ⟨0, 0, 0, by ring, by ring, by ring⟩

theorem affineConflict_add {R : ι → ι → Prop} {F G : (ι → ℝ) → ℝ}
    (hF : AffineConflict F R) (hG : AffineConflict G R) :
    AffineConflict (fun x => F x + G x) R := by
  intro x i j hij hR
  obtain ⟨A, B, C, h0, h1, h2⟩ := hF x i j hij hR
  obtain ⟨A', B', C', h0', h1', h2'⟩ := hG x i j hij hR
  refine ⟨A + A', B + B', C + C', ?_, ?_, ?_⟩
  · dsimp only
    rw [h0, h0']; ring
  · dsimp only
    rw [h1, h1']; ring
  · dsimp only
    rw [h2, h2']; ring

theorem affineConflict_smul {R : ι → ι → Prop} {F : (ι → ℝ) → ℝ}
    (hF : AffineConflict F R) (c : ℝ) : AffineConflict (fun x => c * F x) R := by
  intro x i j hij hR
  obtain ⟨A, B, C, h0, h1, h2⟩ := hF x i j hij hR
  refine ⟨c * A, c * B, c * C, ?_, ?_, ?_⟩
  · dsimp only
    rw [h0]; ring
  · dsimp only
    rw [h1]; ring
  · dsimp only
    rw [h2]; ring

theorem affineConflict_sum {κ : Type*} (t : Finset κ)
    (F : κ → (ι → ℝ) → ℝ) {R : ι → ι → Prop}
    (hF : ∀ a ∈ t, AffineConflict (F a) R) :
    AffineConflict (fun x => ∑ a ∈ t, F a x) R := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using affineConflict_zero R
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact affineConflict_add (hF a (Finset.mem_insert_self a t))
      (ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)))

def cliquePolynomial (family : Finset (Finset ι)) (c : Finset ι → ℝ)
    (x : ι → ℝ) : ℝ := ∑ s ∈ family, c s * monomial s x

theorem affineConflict_cliquePolynomial {R : ι → ι → Prop}
    (family : Finset (Finset ι)) (c : Finset ι → ℝ)
    (hf : ∀ s ∈ family, compatibleSet R s) :
    AffineConflict (cliquePolynomial family c) R := by
  apply affineConflict_sum
  intro s hs
  exact affineConflict_smul (affineConflict_monomial s (hf s hs)) (c s)

variable [Fintype ι]

/-- Compression of any compatible-set squarefree polynomial to a clique support. -/
theorem clique_polynomial_compression {R : ι → ι → Prop}
    (family : Finset (Finset ι)) (c : Finset ι → ℝ)
    (hf : ∀ s ∈ family, compatibleSet R s) (x : ι → ℝ)
    (hx : ∀ k, 0 ≤ x k) :
    ∃ y : ι → ℝ, (∀ k, 0 ≤ y k) ∧ intensity y = intensity x ∧
      cliquePolynomial family c x ≤ cliquePolynomial family c y ∧ compatibleSupport R y := by
  exact exists_compatible_compression (affineConflict_cliquePolynomial family c hf) x hx

theorem clique_polynomial_bound {R : ι → ι → Prop}
    (family : Finset (Finset ι)) (c : Finset ι → ℝ)
    (hf : ∀ s ∈ family, compatibleSet R s) (B : ℝ → ℝ)
    (hB : ∀ y, (∀ k, 0 ≤ y k) → compatibleSupport R y →
      cliquePolynomial family c y ≤ B (intensity y))
    (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k) :
    cliquePolynomial family c x ≤ B (intensity x) := by
  exact bound_from_compatible_support (affineConflict_cliquePolynomial family c hf) B hB x hx

end PoissonReserve
