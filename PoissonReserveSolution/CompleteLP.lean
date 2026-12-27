module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The greedy rule for a budgeted box relaxation (fractional knapsack), exact max = dual min

Setting of P9 (`reserva-dos-bancos.md`, "Precio condicionado por el consumo del banco"):
finitely many states `k ∈ T`, factors `D k`, caps `b k ≥ 0` and a budget `C ≥ 0`.
The relaxation maximizes `∑ D k m k` over `0 ≤ m ≤ b`, `∑ m ≤ C`.

* `lp_weak_duality`: for every feasible `m` and `ζ ≥ 0`,
  `∑ D m ≤ ζ C + ∑ (D - ζ)_+ b` (the dual certificate).
* `lp_greedy`: there are a threshold `ζ ≥ 0` and a feasible `m` with the greedy structure
  (`m = b` on `D > ζ`, `m = 0` on `D < ζ`; `ζ` is `0` or the factor of the last state used,
  i.e. some `D k`) such that `∑ D m` equals the dual value at `ζ`.  Hence the greedy value is
  the exact maximum of the relaxation and the minimum of the dual (`lp_exact`).
* `lpValue_mono`: the exact value is monotone in the caps and the budget.

The statements are general (any finite index type, any real factors).
-/

open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1.LP

set_option linter.unusedSectionVars false

variable {κ : Type*} [DecidableEq κ]

/-- Dual value `ζ C + ∑ (D - ζ)_+ b`. -/
noncomputable def dualValue (T : Finset κ) (D b : κ → ℝ) (C ζ : ℝ) : ℝ :=
  ζ * C + ∑ k ∈ T, max (D k - ζ) 0 * b k

/-- Feasible points of the relaxation. -/
def Feasible (T : Finset κ) (b : κ → ℝ) (C : ℝ) (m : κ → ℝ) : Prop :=
  (∀ k ∈ T, 0 ≤ m k ∧ m k ≤ b k) ∧ ∑ k ∈ T, m k ≤ C

/-- Weak duality. -/
theorem lp_weak_duality (T : Finset κ) (D b : κ → ℝ) (C : ℝ) (m : κ → ℝ)
    (hm : Feasible T b C m) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    ∑ k ∈ T, D k * m k ≤ dualValue T D b C ζ := by
  unfold dualValue
  have h1 : ∑ k ∈ T, D k * m k ≤ ∑ k ∈ T, (ζ * m k + max (D k - ζ) 0 * b k) := by
    refine sum_le_sum fun k hk => ?_
    obtain ⟨h0, hb⟩ := hm.1 k hk
    have hmax := le_max_left (D k - ζ) 0
    have hmax0 := le_max_right (D k - ζ) 0
    nlinarith [mul_le_mul_of_nonneg_left hb hmax0, mul_le_mul_of_nonneg_right hmax h0]
  refine h1.trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have := mul_le_mul_of_nonneg_left hm.2 hζ
  linarith

/-- Mass of the caps strictly above a level. -/
noncomputable def above (T : Finset κ) (D b : κ → ℝ) (v : ℝ) : ℝ :=
  ∑ k ∈ T.filter (fun k => v < D k), b k

/-- The greedy point with threshold `ζ` and fraction `θ` on the states at the threshold. -/
noncomputable def greedyPoint (D b : κ → ℝ) (ζ θ : ℝ) (k : κ) : ℝ :=
  if ζ < D k then b k else if D k = ζ then θ * b k else 0

theorem sum_greedyPoint (T : Finset κ) (D b : κ → ℝ) (ζ θ : ℝ) :
    ∑ k ∈ T, greedyPoint D b ζ θ k =
      above T D b ζ + θ * ∑ k ∈ T.filter (fun k => D k = ζ), b k := by
  unfold greedyPoint above
  rw [sum_ite, mul_sum, sum_ite, sum_const_zero, add_zero, sum_filter, sum_filter, sum_filter,
    sum_filter]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  by_cases h1 : ζ < D k
  · simp [h1, h1.ne']
  · simp [h1]

theorem value_greedyPoint (T : Finset κ) (D b : κ → ℝ) (ζ θ : ℝ) :
    ∑ k ∈ T, D k * greedyPoint D b ζ θ k =
      ∑ k ∈ T.filter (fun k => ζ < D k), D k * b k +
        ζ * (θ * ∑ k ∈ T.filter (fun k => D k = ζ), b k) := by
  unfold greedyPoint
  rw [mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h1 : ζ < D k
  · simp [h1, h1.ne']
  · by_cases h2 : D k = ζ
    · simp [h2]
    · simp [h1, h2]

theorem dualValue_eq (T : Finset κ) (D b : κ → ℝ) (C ζ : ℝ) :
    dualValue T D b C ζ =
      ζ * (C - above T D b ζ) + ∑ k ∈ T.filter (fun k => ζ < D k), D k * b k := by
  unfold dualValue above
  have : ∑ k ∈ T, max (D k - ζ) 0 * b k = ∑ k ∈ T.filter (fun k => ζ < D k), (D k - ζ) * b k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : ζ < D k
    · rw [if_pos h, max_eq_left (by linarith)]
    · rw [if_neg h, max_eq_right (by linarith), zero_mul]
  rw [this, mul_sub, mul_sum]
  simp_rw [sub_mul]
  rw [sum_sub_distrib]
  ring

/-- **Greedy rule.** For caps `b ≥ 0` and budget `C ≥ 0` there is a threshold `ζ ≥ 0`, equal to
`0` or to a factor `D k` of some state, and a fraction `θ ∈ [0,1]` such that the greedy point
(fill the states with `D > ζ`, a fraction `θ` of those with `D = ζ`, nothing below) is feasible
and its value equals the dual value at `ζ`. -/
theorem lp_greedy (T : Finset κ) (D b : κ → ℝ) (C : ℝ) (hb : ∀ k ∈ T, 0 ≤ b k) (hC : 0 ≤ C) :
    ∃ ζ θ : ℝ, 0 ≤ ζ ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ (ζ = 0 ∨ ∃ k ∈ T, D k = ζ) ∧
      Feasible T b C (greedyPoint D b ζ θ) ∧
      ∑ k ∈ T, D k * greedyPoint D b ζ θ k = dualValue T D b C ζ := by
  classical
  set V : Finset ℝ := insert 0 (T.image D) with hV
  set S : Finset ℝ := V.filter (fun v => 0 ≤ v ∧ above T D b v ≤ C) with hS
  have hVne : V.Nonempty := insert_nonempty _ _
  set Mx := V.max' hVne
  have hMx0 : 0 ≤ Mx := le_max' V 0 (mem_insert_self _ _)
  have habove_Mx : above T D b Mx = 0 := by
    unfold above
    rw [filter_false_of_mem, sum_empty]
    intro k hk hlt
    have : D k ≤ Mx := le_max' V (D k) (mem_insert_of_mem (mem_image_of_mem D hk))
    linarith
  have hSne : S.Nonempty := ⟨Mx, mem_filter.mpr ⟨max'_mem V hVne, hMx0, by rw [habove_Mx]; exact hC⟩⟩
  set ζ := S.min' hSne with hζdef
  have hζS : ζ ∈ S := min'_mem S hSne
  obtain ⟨hζV, hζ0, hζC⟩ := mem_filter.mp hζS
  set e := ∑ k ∈ T.filter (fun k => D k = ζ), b k with he
  have he0 : 0 ≤ e := sum_nonneg fun k hk => hb k (mem_filter.mp hk).1
  have habove0 : 0 ≤ above T D b ζ := sum_nonneg fun k hk => hb k (mem_filter.mp hk).1
  have hcase : ζ = 0 ∨ ∃ k ∈ T, D k = ζ := by
    rcases mem_insert.mp hζV with h | h
    · exact Or.inl h
    · obtain ⟨k, hk, hkD⟩ := mem_image.mp h
      exact Or.inr ⟨k, hk, hkD⟩
  by_cases hz : ζ = 0
  · -- threshold zero: fill all positive factors
    refine ⟨ζ, 0, hζ0, le_rfl, zero_le_one, hcase, ⟨fun k hk => ?_, ?_⟩, ?_⟩
    · unfold greedyPoint
      split_ifs
      · exact ⟨hb k hk, le_rfl⟩
      · simp [hb k hk]
      · exact ⟨le_rfl, hb k hk⟩
    · rw [sum_greedyPoint]; linarith
    · rw [value_greedyPoint, dualValue_eq, hz]; ring
  · have hζpos : 0 < ζ := lt_of_le_of_ne hζ0 (Ne.symm hz)
    -- the largest candidate below ζ
    set W : Finset ℝ := V.filter (fun v => v < ζ) with hW
    have hWne : W.Nonempty := ⟨0, mem_filter.mpr ⟨mem_insert_self _ _, hζpos⟩⟩
    set v' := W.max' hWne
    have hv'W : v' ∈ W := max'_mem W hWne
    obtain ⟨hv'V, hv'lt⟩ := mem_filter.mp hv'W
    have hv'0 : 0 ≤ v' := le_max' W 0 (mem_filter.mpr ⟨mem_insert_self _ _, hζpos⟩)
    have hv'notS : v' ∉ S := by
      intro hmem
      have := min'_le S v' hmem
      linarith
    have hv'big : C < above T D b v' := by
      by_contra hcon
      push Not at hcon
      exact hv'notS (mem_filter.mpr ⟨hv'V, hv'0, hcon⟩)
    have hsplit : above T D b v' = above T D b ζ + e := by
      unfold above
      rw [he, ← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hk, hlt⟩
          by_cases h1 : ζ < D k
          · exact Or.inl ⟨hk, h1⟩
          · by_cases h2 : D k = ζ
            · exact Or.inr ⟨hk, h2⟩
            · exfalso
              have hDlt : D k < ζ := lt_of_le_of_ne (not_lt.mp h1) h2
              have hmem : D k ∈ W := mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem D hk), hDlt⟩
              have := le_max' W (D k) hmem
              linarith
        · rintro (⟨hk, h1⟩ | ⟨hk, h2⟩)
          · exact ⟨hk, by linarith⟩
          · exact ⟨hk, by rw [h2]; exact hv'lt⟩
      · rw [disjoint_filter]
        intro k _ h1 h2
        rw [h2] at h1
        exact lt_irrefl _ h1
    have hepos : 0 < e := by linarith
    set θ := (C - above T D b ζ) / e
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) he0
    have hθ1 : θ ≤ 1 := by rw [div_le_one hepos]; linarith
    have hθe : θ * e = C - above T D b ζ := div_mul_cancel₀ _ hepos.ne'
    refine ⟨ζ, θ, hζ0, hθ0, hθ1, hcase, ⟨fun k hk => ?_, ?_⟩, ?_⟩
    · unfold greedyPoint
      have hbk := hb k hk
      split_ifs
      · exact ⟨hbk, le_rfl⟩
      · exact ⟨mul_nonneg hθ0 hbk, by nlinarith⟩
      · exact ⟨le_rfl, hbk⟩
    · rw [sum_greedyPoint, ← he, hθe]; linarith
    · rw [value_greedyPoint, dualValue_eq, ← he, hθe]; ring

/-- **Exact value of the relaxation.** The greedy threshold gives simultaneously the maximum of
the primal and the minimum of the dual over `ζ ≥ 0`. -/
theorem lp_exact (T : Finset κ) (D b : κ → ℝ) (C : ℝ) (hb : ∀ k ∈ T, 0 ≤ b k) (hC : 0 ≤ C) :
    ∃ ζ : ℝ, 0 ≤ ζ ∧ (ζ = 0 ∨ ∃ k ∈ T, D k = ζ) ∧
      IsGreatest {v | ∃ m, Feasible T b C m ∧ v = ∑ k ∈ T, D k * m k} (dualValue T D b C ζ) ∧
      IsLeast {v | ∃ ζ', 0 ≤ ζ' ∧ v = dualValue T D b C ζ'} (dualValue T D b C ζ) := by
  obtain ⟨ζ, θ, hζ0, -, -, hcase, hfeas, hval⟩ := lp_greedy T D b C hb hC
  refine ⟨ζ, hζ0, hcase, ⟨⟨_, hfeas, hval.symm⟩, ?_⟩, ⟨⟨ζ, hζ0, rfl⟩, ?_⟩⟩
  · rintro v ⟨m, hm, rfl⟩
    exact lp_weak_duality T D b C m hm ζ hζ0
  · rintro v ⟨ζ', hζ', rfl⟩
    rw [← hval]
    exact lp_weak_duality T D b C _ hfeas ζ' hζ'

/-- The exact value of the relaxation (the common value of the primal max and the dual min). -/
noncomputable def lpValue (T : Finset κ) (D b : κ → ℝ) (C : ℝ) : ℝ :=
  sInf {v | ∃ ζ, 0 ≤ ζ ∧ v = dualValue T D b C ζ}

theorem lpValue_isGreatest (T : Finset κ) (D b : κ → ℝ) (C : ℝ) (hb : ∀ k ∈ T, 0 ≤ b k)
    (hC : 0 ≤ C) :
    IsGreatest {v | ∃ m, Feasible T b C m ∧ v = ∑ k ∈ T, D k * m k} (lpValue T D b C) := by
  obtain ⟨ζ, -, -, hG, hL⟩ := lp_exact T D b C hb hC
  rw [lpValue, hL.csInf_eq]
  exact hG

theorem le_lpValue (T : Finset κ) (D b : κ → ℝ) (C : ℝ) (hb : ∀ k ∈ T, 0 ≤ b k) (hC : 0 ≤ C)
    (m : κ → ℝ) (hm : Feasible T b C m) : ∑ k ∈ T, D k * m k ≤ lpValue T D b C :=
  (lpValue_isGreatest T D b C hb hC).2 ⟨m, hm, rfl⟩

theorem lpValue_le_dual (T : Finset κ) (D b : κ → ℝ) (C : ℝ) (hb : ∀ k ∈ T, 0 ≤ b k)
    (hC : 0 ≤ C) (ζ : ℝ) (hζ : 0 ≤ ζ) : lpValue T D b C ≤ dualValue T D b C ζ := by
  obtain ⟨ζ₀, -, -, -, hL⟩ := lp_exact T D b C hb hC
  rw [lpValue, hL.csInf_eq]
  exact hL.2 ⟨ζ, hζ, rfl⟩

/-- Monotonicity of the exact value in the caps and the budget. -/
theorem lpValue_mono (T : Finset κ) (D b b' : κ → ℝ) (C C' : ℝ) (hb : ∀ k ∈ T, 0 ≤ b k)
    (hC : 0 ≤ C) (hbb : ∀ k ∈ T, b k ≤ b' k) (hCC : C ≤ C') :
    lpValue T D b C ≤ lpValue T D b' C' := by
  obtain ⟨m, hm, hv⟩ := (lpValue_isGreatest T D b C hb hC).1
  rw [hv]
  refine le_lpValue T D b' C' (fun k hk => (hb k hk).trans (hbb k hk)) (hC.trans hCC) m
    ⟨fun k hk => ⟨(hm.1 k hk).1, (hm.1 k hk).2.trans (hbb k hk)⟩, hm.2.trans hCC⟩

end PoissonReserve.Paper1.LP
