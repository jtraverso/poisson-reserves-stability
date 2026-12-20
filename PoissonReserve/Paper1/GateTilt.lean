module

public import PoissonReserve.Paper1.GateBankAlgebra
public import PoissonReserve.RescueGateIncidence
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Tactic.ComputeDegree

/-!
# Gate tilting and the grouped comparison (P2)

The gates are tilted one at a time. Averaging a gate preserves every remaining likelihood-ratio
bound, so no independence of the tilted gates is used.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1
open R019

/-- Independent gates that are closed (`false`) with probability `α`. -/
def closedWeight (α : ℝ) (b : Bool) : ℝ := if b then 1 - α else α

theorem closedWeight_nonneg {α : ℝ} (h : 0 ≤ α) (h1 : α ≤ 1) (b : Bool) : 0 ≤ closedWeight α b := by
  cases b <;> simp [closedWeight, h, h1]

def gateSum {B : Type*} [Fintype B] (w : Bool → ℝ) (f : (B → Bool) → ℝ) : ℝ := by
  classical exact ∑ z : B → Bool, (∏ b, w (z b)) * f z

theorem gateSum_option {B : Type*} [Fintype B] (w : Bool → ℝ) (f : (Option B → Bool) → ℝ) :
    gateSum w f = gateSum w fun z : B → Bool => ∑ a, w a * f (fun o => o.elim a z) := by
  classical
  unfold gateSum
  have hf : ∀ z : Option B → Bool, (fun o : Option B => o.elim (z none) fun b => z (some b)) = z := by
    intro z; funext o; cases o <;> rfl
  have key := Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option B => Bool))
    (fun z => (∏ b, w (z b)) * f z)
    (fun p => (w p.1 * ∏ b, w (p.2 b)) * f (fun o => o.elim p.1 p.2))
    (fun z => by
      change _ = (w (z none) * ∏ b, w (z (some b))) * f (fun o => o.elim (z none) fun b => z (some b))
      rw [hf, Fintype.prod_option])
  trans ∑ p : Bool × (B → Bool), (w p.1 * ∏ b, w (p.2 b)) * f (fun o => o.elim p.1 p.2)
  · convert key
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem gateSum_equiv {B B' : Type*} [Fintype B] [Fintype B'] (φ : B ≃ B') (w : Bool → ℝ)
    (f : (B' → Bool) → ℝ) : gateSum w f = gateSum w fun z : B → Bool => f (z ∘ φ.symm) := by
  classical
  unfold gateSum
  rw [← (Equiv.arrowCongr φ (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : (Equiv.arrowCongr φ (Equiv.refl Bool)) z = z ∘ φ.symm := rfl
  rw [e, ← φ.prod_comp]
  simp

/-- `z'` is `z` with the closed gate `b` opened. -/
def OpensAt {B : Type*} (b : B) (z z' : B → Bool) : Prop :=
  z b = false ∧ z' b = true ∧ ∀ c, c ≠ b → z c = z' c

theorem two_point_tilt {p0 p1 g0 g1 κ α : ℝ} (hg : g1 ≤ g0) (hp : p0 ≤ κ * p1)
    (hα1 : α ≤ 1) (hκ : κ * (1 - α) ≤ 3 * α) (hp1 : 0 ≤ p1) :
    3/4 * (p1 * g1) + 1/4 * (p0 * g0) ≤ (3/4 * p1 + 1/4 * p0) * ((1 - α) * g1 + α * g0) := by
  have h1 : p0 * (1 - α) ≤ 3 * α * p1 := by
    have h2 := mul_le_mul_of_nonneg_right hp (sub_nonneg.2 hα1)
    have h3 := mul_le_mul_of_nonneg_right hκ hp1
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hg) (sub_nonneg.2 h1)]

theorem gate_tilt {B : Type*} [Fintype B] (κ α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hκ : κ * (1 - α) ≤ 3 * α) :
    ∀ (P G : (B → Bool) → ℝ), (∀ z, 0 ≤ P z) →
      (∀ b z z', OpensAt b z z' → P z ≤ κ * P z') → (∀ b z z', OpensAt b z z' → G z' ≤ G z) →
      gateSum bernoulliGateWeight (fun z => P z * G z) ≤
        gateSum bernoulliGateWeight P * gateSum (closedWeight α) G := by
  refine Fintype.induction_empty_option (P := fun B _ => ∀ (P G : (B → Bool) → ℝ), (∀ z, 0 ≤ P z) →
      (∀ b z z', OpensAt b z z' → P z ≤ κ * P z') → (∀ b z z', OpensAt b z z' → G z' ≤ G z) →
      gateSum bernoulliGateWeight (fun z => P z * G z) ≤
        gateSum bernoulliGateWeight P * gateSum (closedWeight α) G) ?_ ?_ ?_ B
  · intro B B' _ φ ih P G hP hPr hG
    let _ := Fintype.ofEquiv B' φ.symm
    have hop : ∀ b z z', OpensAt b z z' → OpensAt (φ b) (z ∘ φ.symm) (z' ∘ φ.symm) := by
      intro b z z' h
      refine ⟨by simpa using h.1, by simpa using h.2.1, fun c hc => h.2.2 _ fun he => hc ?_⟩
      rw [← he]; simp
    have h := ih (fun z => P (z ∘ φ.symm)) (fun z => G (z ∘ φ.symm)) (fun z => hP _)
      (fun b z z' h => hPr _ _ _ (hop b z z' h)) (fun b z z' h => hG _ _ _ (hop b z z' h))
    rw [gateSum_equiv φ, gateSum_equiv φ _ P, gateSum_equiv φ _ G]
    convert h
  · intro P G _ _ _
    simp [gateSum]
  · intro B _ ih P G hP hPr hG
    rw [gateSum_option, gateSum_option _ P, gateSum_option _ G]
    have hsome : ∀ a b (z z' : B → Bool), OpensAt b z z' →
        OpensAt (some b) (fun o : Option B => o.elim a z) (fun o => o.elim a z') := by
      intro a b z z' h
      refine ⟨h.1, h.2.1, fun c hc => ?_⟩
      cases c with
      | none => rfl
      | some c => exact h.2.2 c fun he => hc (congrArg some he)
    have hnone : ∀ z : B → Bool,
        OpensAt none (fun o : Option B => o.elim false z) (fun o => o.elim true z) := by
      intro z
      refine ⟨rfl, rfl, fun c hc => ?_⟩
      cases c with
      | none => exact absurd rfl hc
      | some c => rfl
    refine le_trans ?_ (ih _ _ ?_ ?_ ?_)
    · unfold gateSum
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun b _ => bernoulliGateWeight_nonneg _)
      have h := two_point_tilt (hG none _ _ (hnone z)) (hPr none _ _ (hnone z)) hα1 hκ (hP _)
      simpa [Fintype.sum_bool, bernoulliGateWeight, closedWeight] using h
    · intro z
      exact Finset.sum_nonneg fun a _ => mul_nonneg (bernoulliGateWeight_nonneg a) (hP _)
    · intro b z z' h
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hPr _ _ _ (hsome a b z z' h)) (bernoulliGateWeight_nonneg a)
      linarith
    · intro b z z' h
      exact Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hG _ _ _ (hsome a b z z' h)) (closedWeight_nonneg hα0 hα1 a)

/-! ### Independent closed gates give the product of the groups -/

variable {ι B : Type*} [Fintype ι] [Fintype B]

/-- Row factor: active exactly when its opposite gate `h i` exists and is closed. -/
def gateRow (θ : ℝ) (h : ι → Option B) (z : B → Bool) (i : ι) : ℝ[X] :=
  match h i with
  | none => 1
  | some b => if z b then 1 else 1 + C θ * X

omit [Fintype ι] [Fintype B] in
theorem gateRow_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (h : ι → Option B) (z : B → Bool) (i : ι) :
    PLE 0 (gateRow θ h z i) := by
  unfold gateRow
  split
  · exact PLE.one_nonneg
  · split_ifs
    · exact PLE.one_nonneg
    · exact single_nonneg hθ

theorem one_le_single {θ : ℝ} (hθ : 0 ≤ θ) : PLE 1 (1 + C θ * X) := by
  simpa using (PLE.refl 1).add ((PLE.C_nonneg hθ).mul_nonneg PLE.X_nonneg)

omit [Fintype ι] [Fintype B] in
theorem gateRow_antitone {θ : ℝ} (hθ : 0 ≤ θ) (h : ι → Option B) {b : B} {z z' : B → Bool}
    (hz : OpensAt b z z') (i : ι) : PLE (gateRow θ h z' i) (gateRow θ h z i) := by
  unfold gateRow
  split
  · exact PLE.refl _
  · rename_i c _
    by_cases hc : c = b
    · subst c
      rw [hz.1, hz.2.1]
      simpa using one_le_single hθ
    · rw [hz.2.2 c hc]
      exact PLE.refl _

open Classical in
/-- Number of rows reading gate `b`. -/
def gateLoad (h : ι → Option B) (b : B) : ℕ := (Finset.univ.filter fun i => h i = some b).card

theorem gateLoad_sum_le (h : ι → Option B) : ∑ b, gateLoad h b ≤ Fintype.card ι := by
  classical
  unfold gateLoad
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro b _ c _ hbc
    refine Finset.disjoint_left.2 fun i hi hj => hbc ?_
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := (Finset.mem_filter.1 hj).2
    exact Option.some.inj (h1.symm.trans h2)

theorem gateRow_prod (θ : ℝ) (h : ι → Option B) (z : B → Bool) :
    ∏ i, gateRow θ h z i = ∏ b, (if z b then 1 else (1 + C θ * X : ℝ[X]) ^ gateLoad h b) := by
  classical
  have hrow : ∀ i, gateRow θ h z i =
      ∏ b, if h i = some b then (if z b then 1 else (1 + C θ * X : ℝ[X])) else 1 := by
    intro i
    unfold gateRow
    cases hi : h i with
    | none => simp
    | some b => simp
  simp_rw [hrow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  unfold gateLoad
  split_ifs
  · rw [one_pow]
  · congr!

theorem closed_groups (α θ : ℝ) (h : ι → Option B) (J : ℕ) (c : ℕ → ℝ) :
    gateSum (closedWeight α) (fun z => diffEvalTrunc J c (∏ i, gateRow θ h z i)) =
      diffEvalTrunc J c (∏ b, gateGroup α θ (gateLoad h b)) := by
  classical
  unfold gateSum
  have e : ∏ b, gateGroup α θ (gateLoad h b) =
      ∑ z : B → Bool, C (∏ b, closedWeight α (z b)) * ∏ i, gateRow θ h z i := by
    have hb : ∀ b, gateGroup α θ (gateLoad h b) = ∑ a : Bool, C (closedWeight α a) *
        (if a then 1 else (1 + C θ * X : ℝ[X]) ^ gateLoad h b) := by
      intro b; simp [gateGroup, closedWeight]
    simp_rw [hb]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.prod_mul_distrib, gateRow_prod, map_prod]
  rw [e, diffEvalTrunc_sum]
  exact Finset.sum_congr rfl fun z _ => (diffEvalTrunc_C_mul _ _ _ _).symm

/-! ### Theorem (1) of R025 -/

def gateTheta (q c : ℝ) : ℝ := c / (q + c)
def gateAlpha (θ : ℝ) : ℝ := 1 / (1 + 3 * (1 - θ) ^ 2)

theorem gateTheta_bounds {q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c) :
    0 ≤ gateTheta q c ∧ gateTheta q c < 1 := by
  unfold gateTheta
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem gateAlpha_bounds (θ : ℝ) : 0 ≤ gateAlpha θ ∧ gateAlpha θ ≤ 1 := by
  unfold gateAlpha
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (1 - θ)])⟩

/-- The gate-aware bank factor `K_j^*`, for survival `q` and normalized trigger `c = λ/d`. -/
def gateBankFactor (d q c : ℝ) (j : ℕ) : ℝ :=
  diffEvalTrunc j (rescueBankRho d) (gatePoly (gateAlpha (gateTheta q c)) (gateTheta q c) j)

/-- **Gate-aware bank comparison.** `x`, `y` are the ordinary and normalized rescue row weights. -/
theorem gate_aware_bank_comparison (d q c : ℝ) (hd : 0 < d) (hq : 0 < q) (hc : 0 ≤ c)
    (hphys : 2 * (Fintype.card ι : ℝ) ≤ d + 1) (h : ι → Option B)
    (hload : ∀ b, gateLoad h b ≤ 2) (x y : (B → Bool) → ι → ℝ)
    (hx : ∀ z i, 0 ≤ x z i) (hy : ∀ z i, 0 ≤ y z i)
    (hzero : ∀ z i, (∀ b, h i = some b → z b = true) → y z i = 0)
    (hfrac : ∀ z i, y z i ≤ gateTheta q c * (x z i + y z i))
    (hratio : ∀ b z z', OpensAt b z z' → ∏ i, (x z i + y z i) ≤
      ((1 - gateTheta q c) ^ 2)⁻¹ * ∏ i, (x z' i + y z' i)) :
    gateSum bernoulliGateWeight (fun z => diffEval (rescueBankRho d) 0
        (∏ i, (C (x z i + y z i) + C (y z i) * X))) ≤
      gateBankFactor d q c (Fintype.card ι) *
        gateSum bernoulliGateWeight (fun z => ∏ i, (x z i + y z i)) := by
  classical
  set θ := gateTheta q c with hθdef
  set α := gateAlpha θ with hαdef
  set j := Fintype.card ι
  obtain ⟨hθ0, hθ1⟩ := gateTheta_bounds hq hc
  obtain ⟨hα0, hα1⟩ := gateAlpha_bounds θ
  have hρ := rescueBankRho_diffs_nonneg d j hd hphys
  have hp0 : ∀ z i, 0 ≤ x z i + y z i := fun z i => add_nonneg (hx z i) (hy z i)
  have hrow : ∀ z, diffEval (rescueBankRho d) 0 (∏ i, (C (x z i + y z i) + C (y z i) * X)) ≤
      (∏ i, (x z i + y z i)) * diffEvalTrunc j (rescueBankRho d) (∏ i, gateRow θ h z i) := by
    intro z
    rw [← diffEvalTrunc_eq j _ _ ?deg, ← diffEvalTrunc_C_mul, map_prod, ← Finset.prod_mul_distrib]
    case deg =>
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp [j])
      compute_degree
    refine diffEvalTrunc_mono j _ hρ (PLE.prod _ _ _ (fun i _ => ?_) fun i _ => ?_)
    · exact (PLE.C_nonneg (hp0 z i)).add_nonneg ((PLE.C_nonneg (hy z i)).mul_nonneg PLE.X_nonneg)
    · have active : y z i = 0 ∨ gateRow θ h z i = 1 + C θ * X := by
        unfold gateRow
        cases hi : h i with
        | none => exact Or.inl (hzero z i (by simp [hi]))
        | some b =>
          cases hb : z b with
          | true => exact Or.inl (hzero z i (by intro b' h'; rw [hi] at h'; cases h'; exact hb))
          | false => right; simp [hb]
      rcases active with h0 | h1
      · rw [h0]
        have hone : PLE 1 (gateRow θ h z i) := by
          unfold gateRow
          split
          · exact PLE.refl _
          · split_ifs
            · exact PLE.refl _
            · exact one_le_single hθ0
        have hx0 := hx z i
        simpa using (PLE.refl (C (x z i))).mul hone (PLE.C_nonneg hx0) PLE.one_nonneg
      · rw [h1, mul_add, mul_one, ← mul_assoc, ← C_mul]
        refine (PLE.refl _).add ((PLE.C_mono ?_).mul (PLE.refl X) (PLE.C_nonneg (hy z i)) PLE.X_nonneg)
        rw [mul_comm]; exact hfrac z i
  have hstep : gateSum bernoulliGateWeight (fun z => diffEval (rescueBankRho d) 0
        (∏ i, (C (x z i + y z i) + C (y z i) * X))) ≤
      gateSum bernoulliGateWeight (fun z => (∏ i, (x z i + y z i)) *
        diffEvalTrunc j (rescueBankRho d) (∏ i, gateRow θ h z i)) := by
    unfold gateSum
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hrow z)
      (Finset.prod_nonneg fun b _ => bernoulliGateWeight_nonneg _)
  have hpos : 0 < (1 - θ) ^ 2 := by have : 0 < 1 - θ := by linarith
                                    positivity
  have hκ : ((1 - θ) ^ 2)⁻¹ * (1 - α) ≤ 3 * α := by
    rw [hαdef]; unfold gateAlpha
    apply le_of_eq
    have h1 : (1 + 3 * (1 - θ) ^ 2) ≠ 0 := by positivity
    have h2 := hpos.ne'
    rw [inv_mul_eq_div, div_eq_iff h2]
    generalize (1 - θ) ^ 2 = w at *
    field_simp
    ring
  have htilt := gate_tilt ((1 - θ) ^ 2)⁻¹ α hα0 hα1 hκ (fun z => ∏ i, (x z i + y z i))
    (fun z => diffEvalTrunc j (rescueBankRho d) (∏ i, gateRow θ h z i))
    (fun z => Finset.prod_nonneg fun i _ => hp0 z i) hratio
    (fun b z z' hz => diffEvalTrunc_mono j _ hρ (PLE.prod _ _ _
      (fun i _ => gateRow_nonneg hθ0 h z' i) fun i _ => gateRow_antitone hθ0 h hz i))
  rw [closed_groups] at htilt
  have hgroup : diffEvalTrunc j (rescueBankRho d) (∏ b, gateGroup α θ (gateLoad h b)) ≤
      gateBankFactor d q c j := diffEvalTrunc_mono j _ hρ
    ((gateGroup_prod_le hα0 hα1 hθ0 Finset.univ _ fun b _ => hload b).trans
      (gatePoly_mono_index hα0 hα1 hθ0 (gateLoad_sum_le h)))
  refine hstep.trans (htilt.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right hgroup ?_
  unfold gateSum
  exact Finset.sum_nonneg fun z _ => mul_nonneg
    (Finset.prod_nonneg fun b _ => bernoulliGateWeight_nonneg _) (Finset.prod_nonneg fun i _ => hp0 z i)

end PoissonReserve.Paper1
