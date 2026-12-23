module

public import PoissonReserveAtlasSolution
public import PoissonReserve.Paper1.ExamplesNumeric

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

universe u

section Cycle
variable {E B R V : Type u} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

theorem rescue_marginal_191 : rescuePathMarginal ((191 : ℕ) : ℝ) 1 = 384425 / 1732752 := by
  norm_num [rescuePathMarginal, R016.endpointMarginal]

/-- The atlas reserve on a network with 48 blocks and 192 vertices, rescue law at `λ = 1`. -/
theorem cycle_reserve (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (hB : Fintype.card B = 48) (hV : Fintype.card V = 192) :
    FactorialReserve (markedPathWeight net emb ((191 : ℕ) : ℝ) 1) (markedPathOutput net emb)
      (paper1Target / 48) 96 := by
  have := bankState_nonempty_of_odd_parameter (V := V) 191 hV (by norm_num)
  have h := large_block_reserves.{u}.1 E B R V net emb 191 hV (by norm_num) (by norm_num) (by omega)
    (show 48 ≤ Fintype.card B by omega) 1 zero_le_one le_rfl
  rw [hB] at h
  simpa only [Nat.cast_ofNat] using h

omit [Fintype E] in
/-- Exact intensity of a resource with 48 edges: `Λ_F = 48 · 384425/1732752 = 384425/36099`. -/
theorem cycle_intensity (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (hV : Fintype.card V = 192) (F : Finset E) (hF : F.card = 48) :
    ∑ e ∈ F, marginalMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1) (markedPathOutput net emb) e =
      384425 / 36099 := by
  have := bankState_nonempty_of_odd_parameter (V := V) 191 hV (by norm_num)
  rw [Finset.sum_congr rfl fun e _ => markedPath_marginal_nat net emb 191 hV (by norm_num) 1 e,
    Finset.sum_const, hF, rescue_marginal_191]
  norm_num

/-! ### P10 -/

/-- P10 example, unconditional: overload `X_F ≥ 26` of a fixed resource of 48 edges has
probability below the budget `2·10⁻⁴` (degree `j = 16`). -/
theorem overload_example_unconditional (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F : Finset E) (hF : F.card = 48) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 26 ≤ (markedPathOutput net emb ω ∩ F).card) < 195248083 / 10 ^ 12 := by
  have hb := (cycle_reserve net emb hB hV).overload F 26 16 (by norm_num) (by norm_num)
  rw [cycle_intensity net emb hV F hF] at hb
  exact hb.trans_lt overload_atlas_value_sharp

theorem overload_example_budget (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F : Finset E) (hF : F.card = 48) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 26 ≤ (markedPathOutput net emb ω ∩ F).card) < 1 / 5000 :=
  (overload_example_unconditional net emb hB hV F hF).trans (by norm_num)

/-- Above the rank `2s = 96` the overload is impossible. -/
theorem overload_example_above_rank (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F : Finset E) (k : ℕ) (hk : 96 < k) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => k ≤ (markedPathOutput net emb ω ∩ F).card) = 0 :=
  (cycle_reserve net emb hB hV).overload_above_rank F k hk

/-! ### P11 -/

/-- Two independent stages: the joint weight is the product law. -/
theorem pathWeight_two {Ω : Type*} (μ : Ω → ℝ) (ω : Fin 2 → Ω) :
    pathWeight (fun _ _ => μ) (fun _ _ _ => ()) 2 0 () ω = μ (ω 0) * μ (ω 1) := by
  simp [pathWeight, Fin.tail]

/-- ... and the composed load is the sum of the two loads. -/
theorem pathLoad_two {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Fin 2 → Ω) :
    pathLoad (fun _ _ _ => ()) (fun i _ ω => X i ω) 2 0 () ω = X 0 (ω 0) + X 1 (ω 1) := by
  simp [pathLoad, Fin.tail]

/-- P11 example, common rate with real capacities `q = 48/g`, degree 32. -/
theorem composition_example_common_rate (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F : ℕ → Finset E) (hF : ∀ i, (F i).card = 48) :
    eventMass (pathWeight (fun _ _ => markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
        (fun _ _ _ => ()) 2 0 ())
      (fun ω => 52 ≤ pathLoad (fun _ _ _ => ())
        (fun i _ ω => (markedPathOutput net emb ω ∩ F i).card) 2 0 () ω) < 6005924 / 10 ^ 14 := by
  have hg : (0 : ℝ) < paper1Target := by rw [paper1Target]; norm_num
  have h := composed_common_rate_tail (fun _ _ => markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
    (fun _ _ _ => ()) (fun _ _ => markedPathOutput net emb) (fun i _ => F i)
    (fun _ => 48 / paper1Target) (fun _ => 384425 / 36099) (fun _ => 96)
    ((384425 / 36099) / (48 / paper1Target))
    (fun _ _ => by rw [one_div_div]; exact cycle_reserve net emb hB hV)
    (fun _ => by positivity) (fun i _ => cycle_intensity net emb hV (F i) (hF i))
    (fun _ => by field_simp) 2 (by norm_num) () 52 32 (by norm_num)
    (fun _ => by rw [paper1Target]; norm_num)
  refine h.trans_lt ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [div_factorial_div_choose _ _ 52 32 (by norm_num)]
  have e1 : (384425 / 36099 + 384425 / 36099 : ℝ) = 2 * (384425 / 36099) := by ring
  have e2 : (1 : ℝ) / (48 / paper1Target + 48 / paper1Target) = 18351 / 200000 / 96 := by
    rw [paper1Target]; norm_num
  rw [e1, e2]
  exact composition_common_rate_value

/-- P11 example, integer capacities `N₁ = N₂ = ⌈48/g⌉ = 524`, degree 32. -/
theorem composition_example_integer (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F : ℕ → Finset E) (hF : ∀ i, (F i).card = 48) :
    eventMass (pathWeight (fun _ _ => markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
        (fun _ _ _ => ()) 2 0 ())
      (fun ω => 52 ≤ pathLoad (fun _ _ _ => ())
        (fun i _ ω => (markedPathOutput net emb ω ∩ F i).card) 2 0 () ω) < 6010737 / 10 ^ 14 := by
  have hg : (0 : ℝ) < paper1Target := by rw [paper1Target]; norm_num
  have hceil : ⌈48 / paper1Target⌉₊ = 524 := by rw [paper1Target]; exact ceil_capacity_48
  have hres : ∀ (i : ℕ) (s : Unit), FactorialReserve (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (markedPathOutput net emb) (1 / (48 / paper1Target)) 96 := fun _ _ => by
    rw [one_div_div]; exact cycle_reserve net emb hB hV
  have hcoef := composed_binomial_moment (fun _ _ => markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
    (fun _ _ _ => ()) (fun _ _ => markedPathOutput net emb) (fun i _ => F i)
    (fun _ => 48 / paper1Target) (fun _ => 384425 / 36099) (fun _ => 96)
    (fun _ => ⌈48 / paper1Target⌉₊) hres (fun _ => by positivity)
    (fun _ => by rw [paper1Target]; norm_num) (fun _ => Nat.le_ceil _)
    (fun i _ => cycle_intensity net emb hV (F i) (hF i)) 2 () 32
  have htail := load_tail _ (pathWeight_nonneg (fun _ _ => markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
    (fun _ _ _ => ()) (fun i s => (hres i s).prob.1) 2 0 ())
    (pathLoad (fun _ _ _ => ()) (fun i _ ω => (markedPathOutput net emb ω ∩ F i).card) 2 0 ())
    52 32 (by norm_num)
  refine (htail.trans (div_le_div_of_nonneg_right hcoef (Nat.cast_nonneg _))).trans_lt ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hceil]
  rw [choose_mul_pow_div_choose _ _ 52 32 (by norm_num)]
  have e1 : ((384425 / 36099 + 384425 / 36099 : ℝ) / ((524 + 524 : ℕ) : ℝ)) =
      2 * (384425 / 36099) / 1048 := by norm_num
  rw [e1]
  exact composition_integer_value

/-! ### P12 -/

open scoped PoissonReserve.WeightNumerals in
/-- Costs 1 on `F₁`, 2 on `F₂`, 0 elsewhere. -/
def twoLevelCost (F₁ F₂ : Finset E) (e : E) : ℝ :=
  if e ∈ F₁ then 1 else if e ∈ F₂ then 2 else 0

omit [Fintype E] in
theorem twoLevelCost_nonneg (F₁ F₂ : Finset E) (e : E) : 0 ≤ twoLevelCost F₁ F₂ e := by
  unfold twoLevelCost; split_ifs <;> norm_num

omit [Fintype E] in
theorem twoLevelCost_support (F₁ F₂ : Finset E) (e : E) (he : e ∉ F₁ ∪ F₂) :
    twoLevelCost F₁ F₂ e = 0 := by
  rw [Finset.mem_union, not_or] at he
  simp [twoLevelCost, he.1, he.2]

/-- Exponential substitution at `u = e^t = 7/4`: `Λ(t) = 45 μ / 32`. -/
theorem twoLevel_intensity (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hV : Fintype.card V = 192) (F₁ F₂ : Finset E)
    (hdisj : Disjoint F₁ F₂) (h₁ : F₁.card = 24) (h₂ : F₂.card = 24) :
    lawIntensity (markedPathWeight net emb ((191 : ℕ) : ℝ) 1) (markedPathOutput net emb)
      (expActivity (twoLevelCost F₁ F₂) (Real.log (7 / 4))) = 45 / 32 * (384425 / 36099) := by
  have hw : ∀ e, expActivity (twoLevelCost F₁ F₂) (Real.log (7 / 4)) e =
      3 / 4 * (if e ∈ F₁ then 1 else 0) + 33 / 16 * (if e ∈ F₂ then 1 else 0) := by
    intro e
    unfold expActivity twoLevelCost
    by_cases a : e ∈ F₁
    · have b : e ∉ F₂ := Finset.disjoint_left.mp hdisj a
      simp only [a, b, ite_true, ite_false, mul_one, mul_zero]
      rw [Real.exp_log (by norm_num)]; norm_num
    · by_cases b : e ∈ F₂
      · simp only [a, b, ite_true, ite_false, mul_one, mul_zero]
        rw [show Real.log (7 / 4) * 2 = Real.log (7 / 4) + Real.log (7 / 4) by ring,
          Real.exp_add, Real.exp_log (by norm_num)]
        norm_num
      · simp [a, b]
  have := bankState_nonempty_of_odd_parameter (V := V) 191 hV (by norm_num)
  simp only [lawIntensity, markedPath_marginal_nat net emb 191 hV (by norm_num) 1,
    rescue_marginal_191, hw, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.univ_inter]
  norm_num [h₁, h₂]

theorem exp_neg_log_seven_fourths : Real.exp (-(Real.log (7 / 4) * 42)) = (4 / 7) ^ 42 := by
  rw [Real.exp_neg, show Real.log (7 / 4) * 42 = ((42 : ℕ) : ℝ) * Real.log (7 / 4) by
    push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_num

/-- P12 example: `Pr(W ≥ 42) < 1.60249·10⁻⁴ < 9/50000`, sum cut at the support rank 48. -/
theorem weighted_example (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F₁ F₂ : Finset E) (hdisj : Disjoint F₁ F₂) (h₁ : F₁.card = 24) (h₂ : F₂.card = 24) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 42 ≤ ∑ e ∈ markedPathOutput net emb ω, twoLevelCost F₁ F₂ e) <
        160249 / 10 ^ 9 := by
  have hb := (cycle_reserve net emb hB hV).weighted_load_support (twoLevelCost F₁ F₂)
    (twoLevelCost_nonneg F₁ F₂) (F₁ ∪ F₂) (twoLevelCost_support F₁ F₂) 48
    ((Finset.card_union_le _ _).trans (by omega)) (by norm_num) (Real.log (7 / 4))
    (Real.log_nonneg (by norm_num)) 42
  rw [twoLevel_intensity net emb hV F₁ F₂ hdisj h₁ h₂, exp_neg_log_seven_fourths, paper1Target] at hb
  exact hb.trans_lt weighted_atlas_value

theorem weighted_example_budget (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F₁ F₂ : Finset E) (hdisj : Disjoint F₁ F₂) (h₁ : F₁.card = 24) (h₂ : F₂.card = 24) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 42 ≤ ∑ e ∈ markedPathOutput net emb ω, twoLevelCost F₁ F₂ e) < 9 / 50000 :=
  (weighted_example net emb hB hV F₁ F₂ hdisj h₁ h₂).trans (by norm_num)

/-- P12 example with the majorant `e^{-tb} (1 + Λ/N)^N`, `N = ⌈48/g⌉ = 524`. -/
theorem weighted_example_binomial (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 48) (hV : Fintype.card V = 192)
    (F₁ F₂ : Finset E) (hdisj : Disjoint F₁ F₂) (h₁ : F₁.card = 24) (h₂ : F₂.card = 24) :
    eventMass (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (fun ω => 42 ≤ ∑ e ∈ markedPathOutput net emb ω, twoLevelCost F₁ F₂ e) < 9 / 50000 := by
  have hceil : ⌈48 / paper1Target⌉₊ = 524 := by rw [paper1Target]; exact ceil_capacity_48
  have hb := (cycle_reserve net emb hB hV).weighted_load_binomial (twoLevelCost F₁ F₂)
    (twoLevelCost_nonneg F₁ F₂) (Real.log (7 / 4)) (Real.log_nonneg (by norm_num)) 42
    ⌈48 / paper1Target⌉₊ (by rw [hceil]; norm_num) (by rw [hceil, paper1Target]; norm_num)
    (by rw [paper1Target]; norm_num)
  rw [twoLevel_intensity net emb hV F₁ F₂ hdisj h₁ h₂, exp_neg_log_seven_fourths, hceil] at hb
  refine hb.trans_lt ?_
  have := weighted_binomial_value
  push_cast
  exact this

end Cycle

end PoissonReserve.Paper1
