module

public import PoissonReserve.Paper1.TwoBanksAdaptive
public import PoissonReserve.Paper1.TwoBanksTable48Q

/-!
# P9, two banks: the certified adaptive table

For activities whose three type shares are equal (`L_∅ = L_0 = L_1 = Λ/3`), the dual certificate
of the type relaxation, checked in the kernel (`table16_check`, `table48_check`), gives
`j! J_j ≤ Λ^j C_j(g/s)` for all `j ≤ s` with
* `s = 16`, `d = 32`, `g = 34393/40000 = 0.859825` (uniform optimum `16/31`);
* `s = 48`, `d = 96`, `g = 425919/500000 = 0.851838` (uniform optimum `48/95`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1.TwoBanks

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- A kernel-checked dual certificate gives the profile `C_j(g/s)` for equal type shares. -/
theorem twoBank_share_reserve_of_check {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : 1 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C) {g : ℚ} {zs : List ℚ}
    (hchk : checkTable (Fintype.card R) (Fintype.card C) g zs = true)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hshare : ∀ t, typeShare p a t = lawIntensity (weight p) output a / 3) :
    (∀ j ≤ Fintype.card R, (generatingPolynomial (weight p) output a).coeff j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        degreeProfile ((g : ℝ) / Fintype.card R) j) ∧
    ∀ j, Fintype.card R < j → (generatingPolynomial (weight p) output a).coeff j = 0 := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [generatingPolynomial_coeff_zero _ _ (weight_probability hp hsd)]
        simp [degreeProfile_zero]
      · rw [generatingPolynomial_coeff_one]
        simp [degreeProfile_one, lawIntensity]
    · obtain ⟨hz, hle⟩ := checkTable_sound hchk j hj2 hj
      refine (twoBank_share_profile hp hs hsd a ha hshare j hj _ hz).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg
        (lawIntensity_nonneg _ _ (weight_probability hp hsd).1 a ha) j) (Nat.cast_nonneg _))
      rw [← targetq_cast]
      exact_mod_cast hle
  · rw [generatingPolynomial_coeff]
    exact homogeneousMoment_above_rank _ _ (Fintype.card R) j
      (fun ω _ => (output_card ω).le) hj a

/-- **P9, table row `s = 16`, `d = 32`.** Equal type shares: reserve `g = 34393/40000`. -/
theorem twoBank_table_16_32 {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hR : Fintype.card R = 16) (hC : Fintype.card C = 32)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hshare : ∀ t, typeShare p a t = lawIntensity (weight p) output a / 3) :
    (∀ j ≤ 16, (generatingPolynomial (weight p) output a).coeff j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        degreeProfile ((34393 / 40000 : ℝ) / 16) j) ∧
    ∀ j, 16 < j → (generatingPolynomial (weight p) output a).coeff j = 0 := by
  have h := twoBank_share_reserve_of_check hp (by omega) (by omega)
    (by rw [hR, hC]; exact table16_check) a ha hshare
  rw [hR] at h
  have hg : ((34393 / 40000 : ℚ) : ℝ) = 34393 / 40000 := by norm_num
  simpa [hg] using h

/-- **P9, table row `s = 48`, `d = 96`.** Equal type shares: reserve `g = 425919/500000`. -/
theorem twoBank_table_48_96 {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hR : Fintype.card R = 48) (hC : Fintype.card C = 96)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hshare : ∀ t, typeShare p a t = lawIntensity (weight p) output a / 3) :
    (∀ j ≤ 48, (generatingPolynomial (weight p) output a).coeff j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        degreeProfile ((425919 / 500000 : ℝ) / 48) j) ∧
    ∀ j, 48 < j → (generatingPolynomial (weight p) output a).coeff j = 0 := by
  have h := twoBank_share_reserve_of_check hp (by omega) (by omega)
    (by rw [hR, hC]; exact table48_check) a ha hshare
  rw [hR] at h
  have hg : ((425919 / 500000 : ℚ) : ℝ) = 425919 / 500000 := by norm_num
  simpa [hg] using h

end PoissonReserve.Paper1.TwoBanks
