module

public import PoissonReserve.RescueClocks


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

section ProductMap
variable {I S T : Type*} [Fintype I] [Fintype S] [Fintype T]
  [DecidableEq I] [DecidableEq T]

omit [Fintype T] in
theorem productChoice_observationMass (w : I → S → ℝ) (f : I → S → T) (x : I → T) :
    observationMass (productChoiceWeight w) (fun z i => f i (z i)) x =
      ∏ i, ∑ s, if f i s = x i then w i s else 0 := by
  classical
  unfold observationMass productChoiceWeight
  calc
    _ = ∑ z : I → S, ∏ i, if f i (z i) = x i then w i (z i) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, forall_const, funext_iff]
    _ = _ := (Fintype.prod_sum (fun i s => if f i s = x i then w i s else 0)).symm

end ProductMap

section Clocks
variable {R : Type*} [Fintype R] [DecidableEq R]

def clockProductWeight (a b : R → ℝ) (k : R → Fin 3) : ℝ :=
  productChoiceWeight (fun r => coupledClockWeight (a r) (b r)) k

def clockBinaryWeight (a : R → ℝ) (x : R → Bool) : ℝ :=
  productChoiceWeight (fun r => binaryClockWeight (a r)) x

def clockProductEarly (k : R → Fin 3) : R → Bool := fun r => clockEarly (k r)
def clockProductLate (k : R → Fin 3) : R → Bool := fun r => clockLate (k r)

theorem clockProductWeight_probability (a b : R → ℝ) (ha : ∀ r, 0 ≤ a r)
    (hab : ∀ r, a r ≤ b r) (hb : ∀ r, b r ≤ 1) : probabilityWeights (clockProductWeight a b) := by
  exact productChoiceWeight_probability _ (fun r => coupledClockWeight_probability _ _ (ha r) (hab r) (hb r))

theorem clockBinaryWeight_probability (a : R → ℝ) (ha : ∀ r, 0 ≤ a r)
    (hb : ∀ r, a r ≤ 1) : probabilityWeights (clockBinaryWeight a) := by
  exact productChoiceWeight_probability _ (fun r => binaryClockWeight_probability _ (ha r) (hb r))

theorem clockProductEarly_mass (a b : R → ℝ) (x : R → Bool) :
    observationMass (clockProductWeight a b) clockProductEarly x = clockBinaryWeight a x := by
  unfold clockProductWeight clockProductEarly
  rw [productChoice_observationMass]
  simp_rw [clockEarly_mass]
  rfl

theorem clockProductLate_mass (a b : R → ℝ) (x : R → Bool) :
    observationMass (clockProductWeight a b) clockProductLate x = clockBinaryWeight b x := by
  unfold clockProductWeight clockProductLate
  rw [productChoice_observationMass]
  simp_rw [clockLate_mass]
  rfl

theorem clockProductEarly_expectation (a b : R → ℝ) (F : (R → Bool) → ℝ) :
    (∑ k, clockProductWeight a b k * F (clockProductEarly k)) =
      ∑ x, clockBinaryWeight a x * F x := by
  rw [observationMass_weighted_sum]
  simp_rw [clockProductEarly_mass]

theorem clockProductLate_expectation (a b : R → ℝ) (F : (R → Bool) → ℝ) :
    (∑ k, clockProductWeight a b k * F (clockProductLate k)) =
      ∑ x, clockBinaryWeight b x * F x := by
  rw [observationMass_weighted_sum]
  simp_rw [clockProductLate_mass]

omit [Fintype R] [DecidableEq R] in
theorem clockProduct_monotone (k : R → Fin 3) :
    ∀ r, clockProductEarly k r = true → clockProductLate k r = true := by
  intro r
  exact clockEarly_le_clockLate (k r)

def productClockContinuation (a b : R → ℝ) (x y : R → Bool) : ℝ :=
  ∏ r, clockContinuation (a r) (b r) (x r) (y r)

theorem productClockContinuation_probability (a b : R → ℝ) (ha : ∀ r, 0 ≤ a r)
    (hab : ∀ r, a r ≤ b r) (hb : ∀ r, b r ≤ 1) (x : R → Bool) :
    probabilityWeights (productClockContinuation a b x) := by
  exact productChoiceWeight_probability _
    (fun r => clockContinuation_probability _ _ (ha r) (hab r) (hb r) (x r))

theorem productClockContinuation_transport (a b : R → ℝ) (ha : ∀ r, 0 ≤ a r)
    (hab : ∀ r, a r ≤ b r) (hb : ∀ r, b r ≤ 1) (y : R → Bool) :
    (∑ x, clockBinaryWeight a x * productClockContinuation a b x y) = clockBinaryWeight b y := by
  unfold clockBinaryWeight productChoiceWeight productClockContinuation
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r x => binaryClockWeight (a r) x * clockContinuation (a r) (b r) x (y r))]
  simp_rw [clockContinuation_transport _ _ (ha _) (hab _) (hb _)]


variable {Γ : Type*} [Fintype Γ]

theorem jointClockEarly_expectation (μ : Γ → ℝ) (a b : R → ℝ) (F : Γ × (R → Bool) → ℝ) :
    (∑ z : Γ × (R → Fin 3), μ z.1 * clockProductWeight a b z.2 * F (z.1, clockProductEarly z.2)) =
      ∑ z : Γ × (R → Bool), μ z.1 * clockBinaryWeight a z.2 * F z := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  exact clockProductEarly_expectation a b (fun y => F (x,y))

theorem jointClockLate_expectation (μ : Γ → ℝ) (a b : R → ℝ) (F : Γ × (R → Bool) → ℝ) :
    (∑ z : Γ × (R → Fin 3), μ z.1 * clockProductWeight a b z.2 * F (z.1, clockProductLate z.2)) =
      ∑ z : Γ × (R → Bool), μ z.1 * clockBinaryWeight b z.2 * F z := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  exact clockProductLate_expectation a b (fun y => F (x,y))

end Clocks
end PoissonReserve.R019
