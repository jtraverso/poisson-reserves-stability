module

public import PoissonReserve.Paper1.TwoBanksUniform
public import PoissonReserve.Paper1.TwoBanksTableQ

/-!
# P9, two banks: the type relaxation and its dual (adaptive reserve)

With `w_{i,t} = p_{i,t} m_i(t)`, the masses `m_{a,b}` of the states that use `a` columns of bank 0
and `b` columns of bank 1 satisfy `∑ m_{a,b} = e_j(W)` and
`m_{a,b} ≤ e_{j-a-b}(w_∅) e_a(w_0) e_b(w_1)` (Maclaurin inside each type, collisions between
types allowed in the upper bound). Hence for every `ζ ≥ 0`
`J_j ≤ ζ e_j(W) + ∑_{a,b} (R_d(a) R_d(b) - ζ)_+ e_{j-a-b}(w_∅) e_a(w_0) e_b(w_1)`
(`twoBank_dual_bound`). For equal type shares `Λ/3` this is `Λ^j/j! · lpq s d j ζ`
(`twoBank_share_profile`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1.TwoBanks

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- `w_{i,t} = p_{i,t} m_i(t)`. -/
def typeWeight (p : R → Option (Fin 2) → ℝ) (a : Edge R C → ℝ) (i : R) (t : Option (Fin 2)) : ℝ :=
  p i t * rowMass a i t

/-- Activity share of the type `t`: `L_t = ∑_i w_{i,t}` (so `∑_t L_t = Λ`). -/
def typeShare (p : R → Option (Fin 2) → ℝ) (a : Edge R C → ℝ) (t : Option (Fin 2)) : ℝ :=
  ∑ i, typeWeight p a i t

/-- Count vector `(j - a - b, a, b)` indexed by the type. -/
def kvec (n a b : ℕ) : Option (Fin 2) → ℕ
  | none => n
  | some c => if c = 0 then a else b

theorem sum_pair_indicator (j u v : ℕ) (huv : u + v ≤ j) (X : ℝ) :
    ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1 - a), (if u = a ∧ v = b then X else 0) = X := by
  rw [sum_eq_single_of_mem u (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem v (mem_range.mpr (by omega))]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
  · intro a _ ha
    apply sum_eq_zero
    intro b _
    simp [Ne.symm ha]

theorem swap4 {α β : Type*} (S : Finset α) (T : Finset β) (j : ℕ) (F : α → β → ℕ → ℕ → ℝ) :
    ∑ x ∈ S, ∑ y ∈ T, ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1 - a), F x y a b =
      ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1 - a), ∑ x ∈ S, ∑ y ∈ T, F x y a b := by
  calc _ = ∑ x ∈ S, ∑ a ∈ range (j + 1), ∑ y ∈ T, ∑ b ∈ range (j + 1 - a), F x y a b :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ x ∈ S, ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1 - a), ∑ y ∈ T, F x y a b :=
        sum_congr rfl fun x _ => sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ range (j + 1), ∑ x ∈ S, ∑ b ∈ range (j + 1 - a), ∑ y ∈ T, F x y a b := sum_comm
    _ = _ := sum_congr rfl fun a _ => sum_comm

/-- The state masses of the relaxation. -/
def stateMass (p : R → Option (Fin 2) → ℝ) (a : Edge R C → ℝ) (j u v : ℕ) : ℝ :=
  ∑ A ∈ (univ : Finset R).powersetCard j, ∑ τ, typeMass p τ *
    (if (typeSlice τ A (some 0)).card = u ∧ (typeSlice τ A (some 1)).card = v then
      ∏ i ∈ A, rowMass a i (τ i) else 0)

theorem stateMass_nonneg {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) {a : Edge R C → ℝ}
    (ha : ∀ e, 0 ≤ a e) (j u v : ℕ) : 0 ≤ stateMass p a j u v :=
  sum_nonneg fun A _ => sum_nonneg fun τ _ => mul_nonneg (typeMass_nonneg hp τ) (by
    split_ifs
    · exact prod_nonneg fun i _ => rowMass_nonneg ha i _
    · exact le_rfl)

theorem pair_le (τ : R → Option (Fin 2)) (A : Finset R) (j : ℕ) (hA : A.card = j) :
    (typeSlice τ A (some 0)).card + (typeSlice τ A (some 1)).card ≤ j :=
  hA ▸ typeSlice_bank_card_le τ A

/-- `J_j ≤ ∑_{a,b} R_d(a) R_d(b) m_{a,b}`. -/
theorem coeff_le_states {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) {a : Edge R C → ℝ}
    (ha : ∀ e, 0 ≤ a e) (hsd : Fintype.card R ≤ Fintype.card C) (j : ℕ) :
    (generatingPolynomial (weight p) output a).coeff j ≤
      ∑ u ∈ range (j + 1), ∑ v ∈ range (j + 1 - u),
        bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v * stateMass p a j u v := by
  refine (coeff_le_types hp ha hsd j).trans (le_of_eq ?_)
  have hrw : ∀ A ∈ (univ : Finset R).powersetCard j, ∀ τ : R → Option (Fin 2),
      typeMass p τ * (typeFactor (Fintype.card C) τ A * ∏ i ∈ A, rowMass a i (τ i)) =
      ∑ u ∈ range (j + 1), ∑ v ∈ range (j + 1 - u),
        bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v * (typeMass p τ *
          (if (typeSlice τ A (some 0)).card = u ∧ (typeSlice τ A (some 1)).card = v then
            ∏ i ∈ A, rowMass a i (τ i) else 0)) := by
    intro A hA τ
    have hcard := (mem_powersetCard.mp hA).2
    have hX : ∀ u v : ℕ, bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v *
        (typeMass p τ * (if (typeSlice τ A (some 0)).card = u ∧
          (typeSlice τ A (some 1)).card = v then ∏ i ∈ A, rowMass a i (τ i) else 0)) =
        if (typeSlice τ A (some 0)).card = u ∧ (typeSlice τ A (some 1)).card = v then
          typeMass p τ * (typeFactor (Fintype.card C) τ A * ∏ i ∈ A, rowMass a i (τ i)) else 0 := by
      intro u v
      split_ifs with h
      · rw [typeFactor, Fin.prod_univ_two, h.1, h.2]
        ring
      · ring
    simp_rw [hX]
    rw [sum_pair_indicator j _ _ (pair_le τ A j hcard)]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun τ _ => hrw A hA τ, swap4]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [stateMass, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]

/-- `∑_{a,b} m_{a,b} = e_j(W)`. -/
theorem sum_stateMass {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) (a : Edge R C → ℝ) (j : ℕ) :
    ∑ u ∈ range (j + 1), ∑ v ∈ range (j + 1 - u), stateMass p a j u v =
      elementaryCoefficient univ (rowIntensity p a) j := by
  unfold stateMass
  rw [← swap4]
  rw [elementaryCoefficient]
  refine sum_congr rfl fun A hA => ?_
  have hcard := (mem_powersetCard.mp hA).2
  have h1 : ∀ τ : R → Option (Fin 2), ∑ u ∈ range (j + 1), ∑ v ∈ range (j + 1 - u),
      typeMass p τ * (if (typeSlice τ A (some 0)).card = u ∧ (typeSlice τ A (some 1)).card = v
        then ∏ i ∈ A, rowMass a i (τ i) else 0) = typeMass p τ * ∏ i ∈ A, rowMass a i (τ i) := by
    intro τ
    simp_rw [mul_ite, mul_zero]
    exact sum_pair_indicator j _ _ (pair_le τ A j hcard) _
  rw [sum_congr rfl fun τ _ => h1 τ, typeMass_sum_mul_prod hp]
  rfl

/-- Mass of the type constraints `τ = t` on `B t`. -/
theorem typeMass_constraint_le {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (B : Option (Fin 2) → Finset R) :
    ∑ τ, typeMass p τ * (if ∀ t, ∀ i ∈ B t, τ i = t then (1 : ℝ) else 0) ≤
      ∏ t, ∏ i ∈ B t, p i t := by
  set g : R → Option (Fin 2) → ℝ := fun i t' => if ∀ t, i ∈ B t → t' = t then 1 else 0 with hg
  have hind : ∀ τ : R → Option (Fin 2),
      (if ∀ t, ∀ i ∈ B t, τ i = t then (1 : ℝ) else 0) = ∏ i ∈ univ, g i (τ i) := by
    intro τ
    simp only [hg]
    rw [prod_boole]
    by_cases h : ∀ t, ∀ i ∈ B t, τ i = t
    · rw [if_pos h, if_pos]
      intro i _ t hi
      exact h t i hi
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      intro t i hi
      exact h' i (mem_univ _) t hi
  simp_rw [hind]
  rw [typeMass_sum_mul_prod hp]
  have hR : ∏ t, ∏ i ∈ B t, p i t = ∏ i ∈ univ, ∏ t, (if i ∈ B t then p i t else 1) := by
    rw [prod_comm]
    refine prod_congr rfl fun t _ => ?_
    rw [prod_ite_mem_eq]
  rw [hR]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun t _ => mul_nonneg (hp.1 i t) (by
    simp only [hg]; split_ifs <;> norm_num)) (fun i _ => ?_)
  by_cases hex : ∃ t0, i ∈ B t0
  · obtain ⟨t0, ht0⟩ := hex
    rw [Fintype.sum_eq_single t0 (fun t' ht' => by
      simp only [hg]
      rw [if_neg (fun h => ht' (h t0 ht0)), mul_zero])]
    simp only [hg]
    by_cases hall : ∀ t, i ∈ B t → t0 = t
    · rw [if_pos hall, mul_one, Fintype.prod_eq_single t0 (fun t ht => by
        rw [if_neg (fun hi => ht (hall t hi).symm)]), if_pos ht0]
    · rw [if_neg hall, mul_zero]
      exact prod_nonneg fun t _ => by
        split_ifs
        · exact hp.1 i t
        · norm_num
  · push Not at hex
    simp [hg, hex, hp.2 i]

/-- `m_{a,b} ≤ e_{j-a-b}(w_∅) e_a(w_0) e_b(w_1)`. -/
theorem stateMass_le {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) {a : Edge R C → ℝ}
    (ha : ∀ e, 0 ≤ a e) (j u v : ℕ) :
    stateMass p a j u v ≤
      ∏ t, elementaryCoefficient univ (fun i => typeWeight p a i t) (kvec (j - u - v) u v t) := by
  set k := kvec (j - u - v) u v with hk
  set K : Option (Fin 2) → Finset (Finset R) := fun t => (univ : Finset R).powersetCard (k t)
  set G : R → Option (Fin 2) → ℝ := fun i t => rowMass a i t
  -- per type assignment τ
  have hτ : ∀ τ : R → Option (Fin 2),
      ∑ A ∈ (univ : Finset R).powersetCard j,
        (if (typeSlice τ A (some 0)).card = u ∧ (typeSlice τ A (some 1)).card = v then
          ∏ i ∈ A, rowMass a i (τ i) else 0) ≤
      ∑ B ∈ Fintype.piFinset K, (∏ t, ∏ i ∈ B t, G i t) *
        (if ∀ t, ∀ i ∈ B t, τ i = t then (1 : ℝ) else 0) := by
    intro τ
    rw [← sum_filter]
    set S := ((univ : Finset R).powersetCard j).filter
      (fun A => (typeSlice τ A (some 0)).card = u ∧ (typeSlice τ A (some 1)).card = v)
    set φ : Finset R → Option (Fin 2) → Finset R := fun A t => typeSlice τ A t
    have hφinj : Set.InjOn φ S := by
      intro A _ A' _ h
      ext i
      have hsl : typeSlice τ A (τ i) = typeSlice τ A' (τ i) := congrFun h (τ i)
      simp only [typeSlice, Finset.ext_iff, mem_filter] at hsl
      have := hsl i
      tauto
    set H : (Option (Fin 2) → Finset R) → ℝ := fun B => (∏ t, ∏ i ∈ B t, G i t) *
      (if ∀ t, ∀ i ∈ B t, τ i = t then (1 : ℝ) else 0)
    have hval : ∀ A ∈ S, ∏ i ∈ A, rowMass a i (τ i) = H (φ A) := by
      intro A _
      simp only [H, φ]
      rw [if_pos (show ∀ t, ∀ i ∈ typeSlice τ A t, τ i = t from
        fun t i hi => (mem_filter.mp hi).2), mul_one]
      rw [← prod_fiberwise A τ (fun i => rowMass a i (τ i))]
      refine prod_congr rfl fun t _ => prod_congr rfl fun i hi => ?_
      simp only [G]
      rw [(mem_filter.mp hi).2]
    have hsub : S.image φ ⊆ Fintype.piFinset K := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      obtain ⟨hA1, hA2⟩ := mem_filter.mp hA
      have hcard := (mem_powersetCard.mp hA1).2
      rw [Fintype.mem_piFinset]
      intro t
      simp only [K, φ, mem_powersetCard, subset_univ, true_and]
      have hsum : A.card = (typeSlice τ A none).card + (typeSlice τ A (some 0)).card +
          (typeSlice τ A (some 1)).card := by
        rw [card_eq_sum_card_fiberwise (f := τ) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _)),
          Fintype.sum_option, Fin.sum_univ_two, ← add_assoc]
        rfl
      rcases t with _ | c
      · simp only [hk, kvec]
        omega
      · fin_cases c
        · simp [hk, kvec, hA2.1]
        · simp [hk, kvec, hA2.2]
    have hHnn : ∀ B, 0 ≤ H B := fun B => mul_nonneg
      (prod_nonneg fun t _ => prod_nonneg fun i _ => rowMass_nonneg ha i t)
      (by split_ifs <;> norm_num)
    calc ∑ A ∈ S, ∏ i ∈ A, rowMass a i (τ i) = ∑ A ∈ S, H (φ A) := sum_congr rfl hval
      _ = ∑ B ∈ S.image φ, H B := (sum_image hφinj).symm
      _ ≤ ∑ B ∈ Fintype.piFinset K, H B :=
          sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => hHnn B)
  calc stateMass p a j u v
      = ∑ τ, typeMass p τ * ∑ A ∈ (univ : Finset R).powersetCard j,
          (if (typeSlice τ A (some 0)).card = u ∧ (typeSlice τ A (some 1)).card = v then
            ∏ i ∈ A, rowMass a i (τ i) else 0) := by
        rw [stateMass, sum_comm]
        exact sum_congr rfl fun τ _ => (mul_sum _ _ _).symm
    _ ≤ ∑ τ, typeMass p τ * ∑ B ∈ Fintype.piFinset K, (∏ t, ∏ i ∈ B t, G i t) *
          (if ∀ t, ∀ i ∈ B t, τ i = t then (1 : ℝ) else 0) :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hτ τ) (typeMass_nonneg hp τ)
    _ = ∑ B ∈ Fintype.piFinset K, (∏ t, ∏ i ∈ B t, G i t) *
          ∑ τ, typeMass p τ * (if ∀ t, ∀ i ∈ B t, τ i = t then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun B _ => sum_congr rfl fun τ _ => ?_
        ring
    _ ≤ ∑ B ∈ Fintype.piFinset K, (∏ t, ∏ i ∈ B t, G i t) * ∏ t, ∏ i ∈ B t, p i t :=
        sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (typeMass_constraint_le hp B)
          (prod_nonneg fun t _ => prod_nonneg fun i _ => rowMass_nonneg ha i t)
    _ = ∑ B ∈ Fintype.piFinset K, ∏ t, ∏ i ∈ B t, typeWeight p a i t := by
        refine sum_congr rfl fun B _ => ?_
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun t _ => ?_
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        simp only [G, typeWeight]
        ring
    _ = _ := by
        rw [← prod_univ_sum K (fun t B => ∏ i ∈ B, typeWeight p a i t)]
        rfl

/-- **Dual bound of the type relaxation**, for every `ζ ≥ 0`. -/
theorem twoBank_dual_bound {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) {a : Edge R C → ℝ}
    (ha : ∀ e, 0 ≤ a e) (hsd : Fintype.card R ≤ Fintype.card C) (j : ℕ) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    (generatingPolynomial (weight p) output a).coeff j ≤
      ζ * elementaryCoefficient univ (rowIntensity p a) j +
      ∑ u ∈ range (j + 1), ∑ v ∈ range (j + 1 - u),
        max (bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v - ζ) 0 *
          ∏ t, elementaryCoefficient univ (fun i => typeWeight p a i t) (kvec (j - u - v) u v t) := by
  refine (coeff_le_states hp ha hsd j).trans ?_
  rw [← sum_stateMass hp a j, mul_sum]
  simp_rw [mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  set D := bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v
  have hm := stateMass_nonneg hp ha j u v
  have hU := stateMass_le hp ha j u v
  calc D * stateMass p a j u v = ζ * stateMass p a j u v + (D - ζ) * stateMass p a j u v := by ring
    _ ≤ ζ * stateMass p a j u v + max (D - ζ) 0 * stateMass p a j u v := by
        gcongr
        exact le_max_left _ _
    _ ≤ _ := by
        gcongr

/-! ## Equal type shares -/

theorem cq_cast (s k : ℕ) : ((cq s k : ℚ) : ℝ) = degreeProfile (1 / s) k := by
  simp [cq, degreeProfile, div_eq_mul_inv]

theorem rq_cast {d k : ℕ} (hk : k ≤ d) : ((rq d k : ℚ) : ℝ) = bankRatio d k := by
  rw [bankRatio_eq_prod hk]
  simp [rq]

theorem targetq_cast (s j : ℕ) (g : ℚ) :
    ((targetq s j g : ℚ) : ℝ) = degreeProfile ((g : ℝ) / s) j := by
  simp [targetq, degreeProfile, mul_div_assoc]

/-- Maclaurin inside one type. -/
theorem elementary_type_le {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p) {a : Edge R C → ℝ}
    (ha : ∀ e, 0 ≤ a e) (t : Option (Fin 2)) (k : ℕ) (hk : k ≤ Fintype.card R)
    (hs : 0 < Fintype.card R) :
    elementaryCoefficient univ (fun i => typeWeight p a i t) k ≤
      typeShare p a t ^ k / (k.factorial : ℝ) * degreeProfile (1 / Fintype.card R) k := by
  have h := maclaurin_finset (univ : Finset R) (fun i => typeWeight p a i t) k
    (fun i _ => mul_nonneg (hp.1 i t) (rowMass_nonneg ha i t))
  rw [card_univ, choose_mul_pow_eq _ _ hk hs] at h
  exact h

/-- **Profile for equal type shares.** If the three type shares equal `Λ/3`, then for
`ζ ≥ 0` and `j ≤ s`, `J_j ≤ Λ^j/j! · lpq s d j ζ`. -/
theorem twoBank_share_profile {p : R → Option (Fin 2) → ℝ} (hp : TypeLaw p)
    (hs : 1 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hshare : ∀ t, typeShare p a t = lawIntensity (weight p) output a / 3)
    (j : ℕ) (hjs : j ≤ Fintype.card R) (ζ : ℚ) (hζ : 0 ≤ ζ) :
    (generatingPolynomial (weight p) output a).coeff j ≤
      lawIntensity (weight p) output a ^ j / (j.factorial : ℝ) *
        ((lpq (Fintype.card R) (Fintype.card C) j ζ : ℚ) : ℝ) := by
  set Λ := lawIntensity (weight p) output a with hΛdef
  have hΛ : 0 ≤ Λ := lawIntensity_nonneg _ _ (weight_probability hp hsd).1 a ha
  have hζR : (0 : ℝ) ≤ (ζ : ℝ) := by exact_mod_cast hζ
  have hW : elementaryCoefficient univ (rowIntensity p a) j ≤
      Λ ^ j / (j.factorial : ℝ) * degreeProfile (1 / Fintype.card R) j := by
    have hmac := maclaurin_finset (univ : Finset R) (rowIntensity p a) j
      (fun i _ => rowIntensity_nonneg hp ha i)
    rwa [card_univ, ← lawIntensity_eq hp hsd, choose_mul_pow_eq _ _ hjs hs] at hmac
  refine (twoBank_dual_bound hp ha hsd j ζ hζR).trans ?_
  rw [lpq, Rat.cast_add, Rat.cast_mul, cq_cast, mul_add, Rat.cast_sum, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun u hu => ?_)
  · calc (ζ : ℝ) * elementaryCoefficient univ (rowIntensity p a) j
        ≤ (ζ : ℝ) * (Λ ^ j / (j.factorial : ℝ) * degreeProfile (1 / Fintype.card R) j) :=
          mul_le_mul_of_nonneg_left hW hζR
      _ = _ := by ring
  rw [Rat.cast_sum, mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hu' : u ≤ j := by have := mem_range.mp hu; omega
  have hv' : v ≤ j - u := by have := mem_range.mp hv; omega
  have hud : u ≤ Fintype.card C := by omega
  have hvd : v ≤ Fintype.card C := by omega
  have hk : ∀ t, kvec (j - u - v) u v t ≤ Fintype.card R := by
    intro t
    rcases t with _ | c
    · simp only [kvec]; omega
    · simp only [kvec]; split_ifs <;> omega
  have hprod : ∏ t, elementaryCoefficient univ (fun i => typeWeight p a i t)
      (kvec (j - u - v) u v t) ≤ Λ ^ j / (j.factorial : ℝ) * ((bq (Fintype.card R) j u v : ℚ) : ℝ) := by
    calc ∏ t, elementaryCoefficient univ (fun i => typeWeight p a i t) (kvec (j - u - v) u v t)
        ≤ ∏ t, (typeShare p a t ^ (kvec (j - u - v) u v t) /
            ((kvec (j - u - v) u v t).factorial : ℝ) *
              degreeProfile (1 / Fintype.card R) (kvec (j - u - v) u v t)) :=
          prod_le_prod₀ (fun t _ => elementaryCoefficient_nonneg _ _ _
            (fun i _ => mul_nonneg (hp.1 i t) (rowMass_nonneg ha i t)))
            (fun t _ => elementary_type_le hp ha t _ (hk t) hs)
      _ = _ := by
        obtain ⟨n, hn⟩ : ∃ n, j = n + u + v := ⟨j - u - v, by omega⟩
        have hn' : j - u - v = n := by omega
        rw [Fintype.prod_option, Fin.prod_univ_two]
        simp only [kvec, hshare, hn', show (1 : Fin 2) ≠ 0 by decide, if_false, if_true]
        rw [bq, hn']
        push_cast
        rw [cq_cast, cq_cast, cq_cast, hn]
        have h1 : ((n + u + v).factorial : ℝ) ≠ 0 := by positivity
        have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
        have h3 : (u.factorial : ℝ) ≠ 0 := by positivity
        have h4 : (v.factorial : ℝ) ≠ 0 := by positivity
        rw [pow_add, pow_add, pow_add, pow_add, div_pow, div_pow, div_pow]
        field_simp
  split_ifs with hlt
  · have hD : (((rq (Fintype.card C) u * rq (Fintype.card C) v : ℚ)) : ℝ) =
        bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v := by
      push_cast
      rw [rq_cast hud, rq_cast hvd]
    have hlt' : (ζ : ℝ) < bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v := by
      rw [← hD]
      exact_mod_cast hlt
    rw [max_eq_left (by linarith)]
    push_cast
    rw [rq_cast hud, rq_cast hvd]
    calc (bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v - ζ) *
          ∏ t, elementaryCoefficient univ (fun i => typeWeight p a i t) (kvec (j - u - v) u v t)
        ≤ (bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v - ζ) *
            (Λ ^ j / (j.factorial : ℝ) * ((bq (Fintype.card R) j u v : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (by linarith)
      _ = _ := by ring
  · have hle : bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v ≤ (ζ : ℝ) := by
      rw [← rq_cast hud, ← rq_cast hvd]
      push Not at hlt
      exact_mod_cast hlt
    rw [max_eq_right (by linarith)]
    simp

end PoissonReserve.Paper1.TwoBanks
