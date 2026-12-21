module

public import PoissonReserve.Paper1.Final
public import PoissonReserve.Paper1.ExamplesNumeric

/-!
# P10–P12: the examples of Paper 1, unconditional

All hypotheses on the reserve are discharged by `paper1_main` (reserve `g/s`,
`g = paper1Target = 18351/200000`, for both marked laws, every admissible network).

The examples of `SOBRECARGA-091755.md` and `COMPOSICION-Y-CARGAS-PONDERADAS.md` use the rescue
law at `λ = 1` on the cycle of 48 blocks `K_{3,2}` with a uniform bank on 192 vertices
(`d = 191`). The theorems below hold for **every** admissible network with 48 blocks and
192 vertices (the cycle is one of them) and every resource with the stated number of edges;
the edge marginal `384425/1732752` is the exact one of the law (`markedPath_marginal_nat`).

* P10 `overload_example_unconditional`: `Pr(X_F ≥ 26) < 2·10⁻⁴` for `|F| = 48`.
* P11 `composition_example_common_rate`, `composition_example_integer`: two independent
  rescues, `Pr(X₁ + X₂ ≥ 52) < 6.005924·10⁻⁸` (real capacities) and `< 6.010737·10⁻⁸`
  (`N₁ = N₂ = ⌈48/g⌉ = 524`), both below the budget `7·10⁻⁸`.
* P12 `weighted_example`, `weighted_example_binomial`: costs 1 and 2 on 24 + 24 edges,
  `Pr(W ≥ 42) < 1.60249·10⁻⁴` (sum cut at the support rank 48) and `< 9/50000` with the
  majorant `(1 + Λ/524)^524`.

The section `Paper2Exports` re-exports, at `paper1Target`, the factorial profile, the overload
bound and the composition (plus the weighted load).
-/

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

/-- `paper1_main` on a network with 48 blocks and 192 vertices, rescue law at `λ = 1`. -/
theorem cycle_reserve (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (hB : Fintype.card B = 48) (hV : Fintype.card V = 192) :
    FactorialReserve (markedPathWeight net emb ((191 : ℕ) : ℝ) 1) (markedPathOutput net emb)
      (paper1Target / 48) 96 := by
  have := bankState_nonempty_of_odd_parameter (V := V) 191 hV (by norm_num)
  have h := paper1_main.{u}.1 E B R V net emb 191 hV (by norm_num) (by norm_num) (by omega)
    (Set.mem_univ _) 1 zero_le_one le_rfl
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
  have hg : (0 : ℝ) < paper1Target := by rw [paper1_gamma]; norm_num
  have h := composed_common_rate_tail (fun _ _ => markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
    (fun _ _ _ => ()) (fun _ _ => markedPathOutput net emb) (fun i _ => F i)
    (fun _ => 48 / paper1Target) (fun _ => 384425 / 36099) (fun _ => 96)
    ((384425 / 36099) / (48 / paper1Target))
    (fun _ _ => by rw [one_div_div]; exact cycle_reserve net emb hB hV)
    (fun _ => by positivity) (fun i _ => cycle_intensity net emb hV (F i) (hF i))
    (fun _ => by field_simp) 2 (by norm_num) () 52 32 (by norm_num)
    (fun _ => by rw [paper1_gamma]; norm_num)
  refine h.trans_lt ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [div_factorial_div_choose _ _ 52 32 (by norm_num)]
  have e1 : (384425 / 36099 + 384425 / 36099 : ℝ) = 2 * (384425 / 36099) := by ring
  have e2 : (1 : ℝ) / (48 / paper1Target + 48 / paper1Target) = 18351 / 200000 / 96 := by
    rw [paper1_gamma]; norm_num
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
  have hg : (0 : ℝ) < paper1Target := by rw [paper1_gamma]; norm_num
  have hceil : ⌈48 / paper1Target⌉₊ = 524 := by rw [paper1_gamma]; exact ceil_capacity_48
  have hres : ∀ (i : ℕ) (s : Unit), FactorialReserve (markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
      (markedPathOutput net emb) (1 / (48 / paper1Target)) 96 := fun _ _ => by
    rw [one_div_div]; exact cycle_reserve net emb hB hV
  have hcoef := composed_binomial_moment (fun _ _ => markedPathWeight net emb ((191 : ℕ) : ℝ) 1)
    (fun _ _ _ => ()) (fun _ _ => markedPathOutput net emb) (fun i _ => F i)
    (fun _ => 48 / paper1Target) (fun _ => 384425 / 36099) (fun _ => 96)
    (fun _ => ⌈48 / paper1Target⌉₊) hres (fun _ => by positivity)
    (fun _ => by rw [paper1_gamma]; norm_num) (fun _ => Nat.le_ceil _)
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
  rw [twoLevel_intensity net emb hV F₁ F₂ hdisj h₁ h₂, exp_neg_log_seven_fourths, paper1_gamma] at hb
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
  have hceil : ⌈48 / paper1Target⌉₊ = 524 := by rw [paper1_gamma]; exact ceil_capacity_48
  have hb := (cycle_reserve net emb hB hV).weighted_load_binomial (twoLevelCost F₁ F₂)
    (twoLevelCost_nonneg F₁ F₂) (Real.log (7 / 4)) (Real.log_nonneg (by norm_num)) 42
    ⌈48 / paper1Target⌉₊ (by rw [hceil]; norm_num) (by rw [hceil, paper1_gamma]; norm_num)
    (by rw [paper1_gamma]; norm_num)
  rw [twoLevel_intensity net emb hV F₁ F₂ hdisj h₁ h₂, exp_neg_log_seven_fourths, hceil] at hb
  refine hb.trans_lt ?_
  have := weighted_binomial_value
  push_cast
  exact this

end Cycle

/-! ## Paper2Exports

Names for what Paper 2 imports from Paper 1, instantiated at `paper1Target = 18351/200000`:
the factorial profile, the overload bound and the composition (and the weighted load). -/

namespace Paper2Exports

/-- The factorial profile of Paper 1 for `s` banks: `C_j(g/s) = ∏_{a<j} (1 - a g/s)`. -/
abbrev paper1Profile (s j : ℕ) : ℝ := degreeProfile (paper1Target / s) j

section Laws
variable {E B R V : Type u} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

/-- Factorial profile of the rescue law: reserve `g/s` up to the physical rank `2s`. -/
theorem rescue_profile (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d : ℕ) (hV : Fintype.card V = d + 1) (hd : 5 ≤ d) (hodd : d % 2 = 1)
    (hs : 1 ≤ Fintype.card B) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    FactorialReserve (markedPathWeight net emb d t) (markedPathOutput net emb)
      (paper1Target / Fintype.card B) (2 * Fintype.card B) :=
  paper1_main.{u}.1 E B R V net emb d hV hd hodd hs (Set.mem_univ _) t ht ht1

/-- Factorial profile of the redirection law. -/
theorem redirection_profile (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d : ℕ) (hV : Fintype.card V = d + 1) (hd : 5 ≤ d)
    (hodd : d % 2 = 1) (hs : 1 ≤ Fintype.card B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    FactorialReserve (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb)
      (paper1Target / Fintype.card B) (2 * Fintype.card B) :=
  paper1_main.{u}.2 E B R V net emb d hV hd hodd hs (Set.mem_univ _) h h0 h1

end Laws

section Generic
variable {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω]

/-- Overload bound (P10) for any law with the Paper 1 profile on `s` banks. -/
theorem overload {μ : Ω → ℝ} {M : Ω → Finset ι} {s : ℕ}
    (h : FactorialReserve μ M (paper1Target / s) (2 * s)) (F : Finset ι) (k j : ℕ)
    (hjk : j ≤ k) (hjr : j ≤ 2 * s) :
    eventMass μ (fun ω => k ≤ (M ω ∩ F).card) ≤
      (∑ e ∈ F, marginalMass μ M e) ^ j * paper1Profile s j / (k.descFactorial j : ℝ) :=
  h.overload F k j hjk hjr

/-- Above the rank `2s` the overload is impossible. -/
theorem overload_above_rank {μ : Ω → ℝ} {M : Ω → Finset ι} {s : ℕ}
    (h : FactorialReserve μ M (paper1Target / s) (2 * s)) (F : Finset ι) (k : ℕ) (hk : 2 * s < k) :
    eventMass μ (fun ω => k ≤ (M ω ∩ F).card) = 0 :=
  h.overload_above_rank F k hk

/-- Weighted load (P12) keeping every factor `C_j(g/s)`. -/
theorem weighted_load {μ : Ω → ℝ} {M : Ω → Finset ι} {s : ℕ}
    (h : FactorialReserve μ M (paper1Target / s) (2 * s)) (c : ι → ℝ) (hc : ∀ e, 0 ≤ c e)
    (t : ℝ) (ht : 0 ≤ t) (b : ℝ) [DecidablePred fun ω => b ≤ ∑ e ∈ M ω, c e] :
    eventMass μ (fun ω => b ≤ ∑ e ∈ M ω, c e) ≤
      Real.exp (-(t * b)) * ∑ j ∈ Finset.range (2 * s + 1),
        lawIntensity μ M (expActivity c t) ^ j / (j.factorial : ℝ) * paper1Profile s j :=
  h.weighted_load c hc t ht b

/-- Weighted load (P12) with the majorant `(1 + Λ(t)/N)^N`, `N = ⌈s/g⌉`. -/
theorem weighted_load_binomial {μ : Ω → ℝ} {M : Ω → Finset ι} {s : ℕ} (hs : 0 < s)
    (h : FactorialReserve μ M (paper1Target / s) (2 * s)) (c : ι → ℝ) (hc : ∀ e, 0 ≤ c e)
    (t : ℝ) (ht : 0 ≤ t) (b : ℝ) [DecidablePred fun ω => b ≤ ∑ e ∈ M ω, c e] :
    eventMass μ (fun ω => b ≤ ∑ e ∈ M ω, c e) ≤
      Real.exp (-(t * b)) * (1 + lawIntensity μ M (expActivity c t) / ⌈s / paper1Target⌉₊) ^
        ⌈s / paper1Target⌉₊ := by
  have hg : (0 : ℝ) < paper1Target := by rw [paper1_gamma]; norm_num
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hq : (0 : ℝ) < s / paper1Target := div_pos hs' hg
  have hN : (0 : ℝ) < ⌈(s : ℝ) / paper1Target⌉₊ := hq.trans_le (Nat.le_ceil _)
  refine h.weighted_load_binomial c hc t ht b _ (by exact_mod_cast hN) ?_ ?_
  · rw [div_le_div_iff₀ hN hs', one_mul]
    have := Nat.le_ceil ((s : ℝ) / paper1Target)
    rw [div_le_iff₀ hg] at this
    linarith
  · have h2 : ((2 * s : ℕ) : ℝ) * (paper1Target / s) = 2 * paper1Target := by
      push_cast; field_simp
    rw [h2, paper1_gamma]
    norm_num

end Generic

section Composition
variable {Ω S ι : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι]
variable (κ : ℕ → S → Ω → ℝ) (next : ℕ → S → Ω → S)
  (M : ℕ → S → Ω → Finset ι) (F : ℕ → S → Finset ι)

/-- Composition (P11), common rate: stages with the Paper 1 profile on `sz i` banks, possibly
chosen from the whole past (state `S`), with deterministic intensities `lam i = ρ sz i / g`.
For `j - 1 ≤ sz i / g` the composed load has the profile `C_j(g / Σ sz)`. -/
theorem composition_common_rate (sz : ℕ → ℕ) (hsz : ∀ i, 0 < sz i) (lam : ℕ → ℝ) (ρ : ℝ)
    (hres : ∀ i s, FactorialReserve (κ i s) (M i s) (paper1Target / sz i) (2 * sz i))
    (hlam : ∀ i s, ∑ e ∈ F i s, marginalMass (κ i s) (M i s) e = lam i)
    (hρ : ∀ i, lam i = ρ * (sz i / paper1Target))
    (m : ℕ) (hm : 0 < m) (s : S) (k j : ℕ) (hjk : j ≤ k)
    (hj : ∀ i, (j : ℝ) - 1 ≤ sz i / paper1Target) :
    eventMass (pathWeight κ next m 0 s)
        (fun ω => k ≤ pathLoad next (fun i s ω => (M i s ω ∩ F i s).card) m 0 s ω) ≤
      (∑ l ∈ Finset.range m, lam l) ^ j / (j.factorial : ℝ) *
        paper1Profile (∑ l ∈ Finset.range m, sz l) j / (k.choose j : ℝ) := by
  have hg : (0 : ℝ) < paper1Target := by rw [paper1_gamma]; norm_num
  have h := composed_common_rate_tail κ next M F (fun i => (sz i : ℝ) / paper1Target) lam
    (fun i => 2 * sz i) ρ (fun i s => by rw [one_div_div]; exact hres i s)
    (fun i => div_pos (by exact_mod_cast hsz i) hg) hlam hρ m hm s k j hjk hj
  have hsum : (1 : ℝ) / ∑ l ∈ Finset.range m, (sz l : ℝ) / paper1Target =
      paper1Target / ((∑ l ∈ Finset.range m, sz l : ℕ) : ℝ) := by
    rw [← Finset.sum_div, one_div_div, Nat.cast_sum]
  rwa [hsum] at h

/-- Composition (P11) with integer capacities `N i = ⌈sz i / g⌉`, valid in every degree. -/
theorem composition_rounded (sz : ℕ → ℕ) (hsz : ∀ i, 0 < sz i) (lam : ℕ → ℝ)
    (hres : ∀ i s, FactorialReserve (κ i s) (M i s) (paper1Target / sz i) (2 * sz i))
    (hlam : ∀ i s, ∑ e ∈ F i s, marginalMass (κ i s) (M i s) e = lam i)
    (m : ℕ) (s : S) (k j : ℕ) (hjk : j ≤ k) :
    eventMass (pathWeight κ next m 0 s)
        (fun ω => k ≤ pathLoad next (fun i s ω => (M i s ω ∩ F i s).card) m 0 s ω) ≤
      ((∑ l ∈ Finset.range m, ⌈(sz l : ℝ) / paper1Target⌉₊).choose j : ℝ) *
        ((∑ l ∈ Finset.range m, lam l) /
          ((∑ l ∈ Finset.range m, ⌈(sz l : ℝ) / paper1Target⌉₊ : ℕ) : ℝ)) ^ j /
        (k.choose j : ℝ) := by
  have hg : (0 : ℝ) < paper1Target := by rw [paper1_gamma]; norm_num
  have hres' : ∀ i s, FactorialReserve (κ i s) (M i s) (1 / ((sz i : ℝ) / paper1Target))
      (2 * sz i) := fun i s => by rw [one_div_div]; exact hres i s
  have hcoef := composed_binomial_moment κ next M F (fun i => (sz i : ℝ) / paper1Target) lam
    (fun i => 2 * sz i) (fun i => ⌈(sz i : ℝ) / paper1Target⌉₊) hres'
    (fun i => div_pos (by exact_mod_cast hsz i) hg)
    (fun i => by
      rw [le_div_iff₀ hg, paper1_gamma]; push_cast
      have : (0 : ℝ) ≤ sz i := Nat.cast_nonneg _
      nlinarith)
    (fun i => Nat.le_ceil _) hlam m s j
  exact (load_tail _ (pathWeight_nonneg κ next (fun i s => (hres i s).prob.1) m 0 s) _ k j hjk).trans
    (div_le_div_of_nonneg_right hcoef (Nat.cast_nonneg _))

end Composition

end Paper2Exports

end PoissonReserve.Paper1
