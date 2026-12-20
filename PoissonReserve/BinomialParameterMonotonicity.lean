module

public import PoissonReserve.BankScalar


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

theorem binomialTransform_mono_start_bounded (c : ℕ → ℝ) (a : ℝ)
    (J n r : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hc : ∀ k < J, c k ≤ c (k + 1)) (hcap : r + n < J) :
    binomialTransform c a n r ≤ binomialTransform c a n (r + 1) := by
  induction n generalizing r with
  | zero => exact hc r (by simpa using hcap)
  | succ n ih =>
      unfold binomialTransform
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih r (by omega)) (sub_nonneg.mpr ha1))
        (mul_le_mul_of_nonneg_left (ih (r + 1) (by omega)) ha)

theorem binomialTransform_mono_parameter_bounded (c : ℕ → ℝ) (a b : ℝ)
    (J n r : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hc : ∀ k < J, c k ≤ c (k + 1)) (hcap : r + n ≤ J) :
    binomialTransform c a n r ≤ binomialTransform c b n r := by
  have ha1 : a ≤ 1 := hab.trans hb1
  have hb : 0 ≤ b := ha.trans hab
  induction n generalizing r with
  | zero => exact le_rfl
  | succ n ih =>
      change (1 - a) * binomialTransform c a n r +
        a * binomialTransform c a n (r + 1) ≤
        (1 - b) * binomialTransform c b n r +
        b * binomialTransform c b n (r + 1)
      have hshift := binomialTransform_mono_start_bounded c b J n r hb hb1 hc (by omega)
      calc
        _ ≤ (1 - a) * binomialTransform c b n r +
            a * binomialTransform c b n (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih r (by omega)) (sub_nonneg.mpr ha1))
            (mul_le_mul_of_nonneg_left (ih (r + 1) (by omega)) ha)
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hshift)]

end PoissonReserve.R019
