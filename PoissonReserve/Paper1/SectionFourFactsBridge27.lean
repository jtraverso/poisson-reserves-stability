module

public import PoissonReserve.Paper1.BridgeAssembly
public import PoissonReserve.Paper1.GateBankFormula
public import PoissonReserve.Paper1.WitnessP8Aux

@[expose] public section

/-!
# §4.6: the generic bridge fails at `(s, d) = (2, 7)`

The bridge inequality of `BridgeRescue g` (transfer cost `gateAwareCost d j t` times an auxiliary
bound `U` with `AuxiliaryBound net (rescueRefinedTime d j t) j U`, against `C_j(g/s)`) is false at
`g = g_f = 1147/12500`, `(s, d, j) = (2, 7, 2)`, `λ = 1`, on the complete two-block network `n27`
whose two shared rows are oriented in opposite directions, through the support of four active
edges `sel 0, …, sel 3` (two private edges, two shared edges).

* `degreeProfile_gf_two`: `C_2(g_f/2) = 23853/25000 = 0.95412`.
* `gateAwareCost_one`: the transfer factor `K_2^*(1) (H_1 b_1/p_Q(1,7))²` at `λ = 1` is
  `22106292084892949195584/21561099315202709736111 ≈ 1.025286`.
* `bridge27_product_ge`: for every admissible `U`, `gateAwareCost 7 2 1 * U ≥ 0.9562`.
* `not_bridgeRescue`: `¬ BridgeRescue (1147/12500)`.
* threshold: the bridge inequality fails on `n27` at `λ = 133/200 = 0.665`
  (`bridge27_fails_665`), while on the four-edge support it holds at `λ = 83/125 = 0.664` with
  `U = 0.933995` (`bridge27_support_holds_664`).
-/

noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1.SectionFour
open PoissonReserve.Paper1 R019 R018

/-! ## The scalar factors at `d = 7`, `j = 2` -/

theorem gateBankFactor_seven_two (q c : ℝ) :
    gateBankFactor 7 q c 2 = 1 + 2 / 5 * gateAlpha (gateTheta q c) * gateTheta q c ^ 2 := by
  unfold gateBankFactor gatePoly diffEvalTrunc
  norm_num [Finset.sum_range_succ, diffs, rescueBankRho, bankDenominator, Finset.prod_range_succ,
    coeff_one, coeff_X, coeff_X_pow, coeff_C_mul]
  rw [← C_pow, ← C_mul, coeff_C_mul_X_pow]
  norm_num
  ring

theorem repairSurvival_seven_two : repairSurvival 7 2 = 13 / 15 := by
  norm_num [repairSurvival, repairHazard, rescueTransferA]

theorem gateAwareCost_seven_two (t : ℝ) :
    gateAwareCost 7 2 t = gateBankFactor 7 (13 / 15) (t / 7) 2 *
      (rescueRefinedVariance 7 2 t *
        (rescueRowMean 7 2 (rescueRefinedTrigger 7 2) t / rescuePathMarginal 7 t) ^ 2) := by
  have hV : 0 ≤ rescueRefinedVariance 7 2 t := by unfold rescueRefinedVariance; positivity
  unfold gateAwareCost
  push_cast
  rw [repairSurvival_seven_two, mul_pow, Real.sq_sqrt hV]

theorem gateAwareCost_one :
    gateAwareCost 7 2 1 = 22106292084892949195584 / 21561099315202709736111 := by
  rw [gateAwareCost_seven_two, gateBankFactor_seven_two]
  norm_num [gateTheta, gateAlpha, rescueRefinedVariance, rescueRefinedAlpha, rescueRefinedTrigger,
    repairSurvival, repairHazard, repairGateMean, rescueTransferA, R016.gainFactor, rescueRowMean,
    rescuePathMarginal, R016.endpointMarginal]

theorem gateAwareCost_665 :
    gateAwareCost 7 2 (133 / 200) =
      3226681352218456085980178432 / 3158593755099195865644901755 := by
  rw [gateAwareCost_seven_two, gateBankFactor_seven_two]
  norm_num [gateTheta, gateAlpha, rescueRefinedVariance, rescueRefinedAlpha, rescueRefinedTrigger,
    repairSurvival, repairHazard, repairGateMean, rescueTransferA, R016.gainFactor, rescueRowMean,
    rescuePathMarginal, R016.endpointMarginal]

theorem gateAwareCost_664 :
    gateAwareCost 7 2 (83 / 125) =
      25154007294734290197838396814912 / 24623441969688309224595560307255 := by
  rw [gateAwareCost_seven_two, gateBankFactor_seven_two]
  norm_num [gateTheta, gateAlpha, rescueRefinedVariance, rescueRefinedAlpha, rescueRefinedTrigger,
    repairSurvival, repairHazard, repairGateMean, rescueTransferA, R016.gainFactor, rescueRowMean,
    rescuePathMarginal, R016.endpointMarginal]

theorem rescueRefinedTime_one : rescueRefinedTime 7 2 1 = 5902 / 7133 := by
  norm_num [rescueRefinedTime, rescueRefinedAlpha, rescueRefinedTrigger, repairSurvival,
    repairHazard, repairGateMean, rescueTransferA, R016.gainFactor]

theorem rescueRefinedTime_665 : rescueRefinedTime 7 2 (133 / 200) = 59891 / 70459 := by
  norm_num [rescueRefinedTime, rescueRefinedAlpha, rescueRefinedTrigger, repairSurvival,
    repairHazard, repairGateMean, rescueTransferA, R016.gainFactor]

theorem rescueRefinedTime_664 : rescueRefinedTime 7 2 (83 / 125) = 149734 / 176141 := by
  norm_num [rescueRefinedTime, rescueRefinedAlpha, rescueRefinedTrigger, repairSurvival,
    repairHazard, repairGateMean, rescueTransferA, R016.gainFactor]

/-- `C_2(g_f/2) = 1 - g_f/2 = 23853/25000 = 0.95412`. -/
theorem degreeProfile_gf_two : degreeProfile ((1147 / 12500 : ℝ) / 2) 2 = 23853 / 25000 := by
  rw [WitnessP8.degreeProfile_two]; norm_num

theorem degreeProfile_gf_two_decimal : (23853 / 25000 : ℝ) = 0.95412 := by norm_num

/-! ## The complete two-block network -/

abbrev TB := Fin 2
abbrev TR := Fin 4
/-- An edge is `(block, local slot, column)`. -/
abbrev TE := Fin 2 × Fin 3 × Fin 2

/-- Rows: `0` private to block `0`, `2` private to block `1`, `1` and `3` shared. -/
def rowAtN : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 2
  | _, _ => 0

def rowFstN : ℕ → ℕ
  | 2 => 1 | _ => 0

def rowSndN : ℕ → ℕ
  | 0 => 0 | _ => 1

def rowAt (b : TB) (s : Fin 3) : TR := ⟨rowAtN b.val s.val % 4, Nat.mod_lt _ (by norm_num)⟩
def rowFst (r : TR) : TB := ⟨rowFstN r.val % 2, Nat.mod_lt _ (by norm_num)⟩
def rowSnd (r : TR) : TB := ⟨rowSndN r.val % 2, Nat.mod_lt _ (by norm_num)⟩

def slotOf (b : TB) (r : TR) : Fin 3 :=
  if rowAt b 0 = r then 0 else if rowAt b 1 = r then 1 else 2

def tRow (e : TE) : TR := rowAt e.1 e.2.1

def tShared (r : TR) : Bool := decide (r.val = 1 ∨ r.val = 3)

def tRequester (e : TE) : Option TB :=
  if tShared (tRow e) then
    some (if rowFst (tRow e) = e.1 then rowSnd (tRow e) else rowFst (tRow e))
  else none

def tLabel (e : TE) : Bool := decide (rowFst (tRow e) = e.1)

theorem rowAt_inj : ∀ (b : TB) (s t : Fin 3), rowAt b s = rowAt b t → s = t := by
  decide +kernel

theorem tEdge_ext : ∀ e f : TE, e.1 = f.1 → e.2.2 = f.2.2 → tRow e = tRow f → e = f := by
  rintro ⟨b, s, c⟩ ⟨b', s', c'⟩ h1 h2 h3
  simp only at h1 h2
  subst h1; subst h2
  have := rowAt_inj b s s' h3
  subst this; rfl

def tPhys : PhysicalIncidence TE TB TR where
  source e := e.1
  requester := tRequester
  column e := e.2.2
  slot b e := slotOf b (tRow e)
  row := tRow
  label := tLabel
  rowShared := tShared
  noLoop := by decide +kernel
  requesterShared := by decide +kernel
  labelSameSource := by decide +kernel
  labelDistinctSource := by decide +kernel
  otherRequester := by decide +kernel
  requesterSameSource := by decide +kernel
  rowSlot := by decide +kernel
  edge_ext := tEdge_ext

theorem slotOf_rowAt : ∀ (b : TB) (s : Fin 3), slotOf b (rowAt b s) = s := by decide +kernel

/-- The complete two-block network. -/
def n27 : CompletePhysicalIncidence TE TB TR where
  toPhysicalIncidence := tPhys
  complete b r c := ⟨(b, r, c), rfl, slotOf_rowAt b r, rfl⟩

/-! ## The four-edge support -/

/-- Private edge of block `0`, shared edge of block `0` (requested by `1`), private edge of
block `1`, shared edge of block `1` (requested by `0`). -/
def sel : Fin 4 → TE := ![(0, 0, 0), (0, 1, 1), (1, 2, 0), (1, 1, 1)]

theorem sel_injective : Function.Injective sel := by
  have h : ∀ i j : Fin 4, sel i = sel j → i = j := by decide +kernel
  exact fun i j hij => h i j hij

def selEmb : Fin 4 ↪ TE := ⟨sel, sel_injective⟩

def S27 : Finset TE := Finset.univ.map selEmb

theorem mem_S27 (e : TE) : e ∈ S27 ↔ ∃ i, sel i = e := by
  simp [S27, selEmb]

theorem sel_pair_compatible :
    ∀ i j : Fin 4, i ≠ j → physicalCompatible n27.toPhysicalIncidence (sel i) (sel j) := by
  unfold physicalCompatible
  decide +kernel

theorem S27_compatible : compatibleSet (physicalCompatible n27.toPhysicalIncidence) S27 := by
  intro e he f hf hef
  obtain ⟨i, rfl⟩ := (mem_S27 e).1 he
  obtain ⟨j, rfl⟩ := (mem_S27 f).1 hf
  exact sel_pair_compatible i j (fun h => hef (h ▸ rfl))

/-! ## Pair inclusions of the auxiliary law on the support -/

theorem card_pair_filter {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {x y : α} (hxy : x ≠ y) :
    (({x, y} : Finset α).filter p).card = (if p x then 1 else 0) + (if p y then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases hx : p x <;> by_cases hy : p y <;> simp [hx, hy, hxy]

def srcI (i : Fin 4) : TB := (sel i).1
def reqI (i : Fin 4) : Option TB := tRequester (sel i)

def outC (i j : Fin 4) (b : TB) : ℕ := (if srcI i = b then 1 else 0) + (if srcI j = b then 1 else 0)
def inC (i j : Fin 4) (b : TB) : ℕ :=
  (if reqI i = some b then 1 else 0) + (if reqI j = some b then 1 else 0)

/-- Normalized pair ratio `q_{ef}/m²` as a product of block factors. -/
def rho (h : ℝ) (i j : Fin 4) : ℝ := ∏ b : TB, normalizedBlockFactor (outC i j b) (inC i j b) h

theorem pair_inclusion (h : ℝ) (h0 : 0 ≤ h) (i j : Fin 4) (hij : i ≠ j) :
    inclusionMass (physicalWeight n27.toPhysicalIncidence h)
      (physicalOutput n27.toPhysicalIncidence) {sel i, sel j} = ((3 + h) / 18) ^ 2 * rho h i j := by
  let e' : S27 := ⟨sel i, (mem_S27 _).2 ⟨i, rfl⟩⟩
  let f' : S27 := ⟨sel j, (mem_S27 _).2 ⟨j, rfl⟩⟩
  have hne : e' ≠ f' := fun hh => hij (sel_injective (congrArg Subtype.val hh))
  have himg : ({e', f'} : Finset S27).image Subtype.val = {sel i, sel j} := by
    simp [e', f', Finset.image_insert]
  rw [← himg]
  change physicalInclusion _ h _ = _
  rw [physicalInclusion_image, physicalRestriction_inclusion _ _ S27_compatible,
    redirectionInclusion_normalized _ h h0, Finset.card_pair hne]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  have ho : (outgoingEdges (restrictIncidence n27.toPhysicalIncidence S27 S27_compatible).source
      {e', f'} b).card = outC i j b := by
    unfold outgoingEdges; rw [card_pair_filter _ hne]; rfl
  have hi : (incomingEdges (restrictIncidence n27.toPhysicalIncidence S27 S27_compatible).requester
      {e', f'} b).card = inC i j b := by
    unfold incomingEdges; rw [card_pair_filter _ hne]; rfl
  rw [ho, hi]

/-- `y(h) = 1 + h/(2(3+h))`, the factor of a block with one selected output and one input. -/
def yF (h : ℝ) : ℝ := 1 + degreeTwoParameter h

theorem nbf_00 (h : ℝ) : normalizedBlockFactor 0 0 h = 1 := by
  norm_num [normalizedBlockFactor, blockFactor]

theorem nbf_01 (h : ℝ) (h0 : 0 ≤ h) : normalizedBlockFactor 0 1 h = 1 := by
  have : (1 : ℝ) + h / 3 ≠ 0 := by positivity
  norm_num [normalizedBlockFactor, blockFactor]
  field_simp
  all_goals (intro hh; linarith)

theorem nbf_vals (h : ℝ) (h0 : 0 ≤ h) :
    normalizedBlockFactor 1 0 h = 1 ∧ normalizedBlockFactor 2 0 h = 3 / 2 ∧
      normalizedBlockFactor 1 1 h = yF h ∧ normalizedBlockFactor 0 1 h = 1 ∧
      normalizedBlockFactor 0 2 h = normalizedBlockFactor 0 2 h := by
  obtain ⟨h1, h2, h3, -, -⟩ := normalizedBlockFactor_small h h0
  exact ⟨h1, h2, h3, nbf_01 h h0, rfl⟩

theorem table_counts : ∀ i j : Fin 4,
    (outC i j 0, inC i j 0, outC i j 1, inC i j 1) =
      (![![(2,0,0,0), (2,0,0,1), (1,0,1,0), (1,1,1,0)],
         ![(2,0,0,1), (2,0,0,2), (1,0,1,1), (1,1,1,1)],
         ![(1,0,1,0), (1,0,1,1), (0,0,2,0), (0,1,2,0)],
         ![(1,1,1,0), (1,1,1,1), (0,1,2,0), (0,2,2,0)]] i j : ℕ × ℕ × ℕ × ℕ) := by
  decide +kernel

theorem rho_eval (h : ℝ) (i j : Fin 4) :
    rho h i j = normalizedBlockFactor (outC i j 0) (inC i j 0) h *
      normalizedBlockFactor (outC i j 1) (inC i j 1) h := by
  rw [rho, Fin.prod_univ_two]

theorem rho_vals (h : ℝ) (h0 : 0 ≤ h) :
    rho h 0 1 = 3 / 2 ∧ rho h 0 2 = 1 ∧ rho h 0 3 = yF h ∧ rho h 1 2 = yF h ∧
      rho h 1 3 = yF h ^ 2 ∧ rho h 2 3 = 3 / 2 ∧
    rho h 1 0 = 3 / 2 ∧ rho h 2 0 = 1 ∧ rho h 3 0 = yF h ∧ rho h 2 1 = yF h ∧
      rho h 3 1 = yF h ^ 2 ∧ rho h 3 2 = 3 / 2 := by
  obtain ⟨n10, n20, n11, n01, -⟩ := nbf_vals h h0
  have n00 := nbf_00 h
  have T := table_counts
  have r : ∀ i j : Fin 4, ∀ a b c d : ℕ, (outC i j 0, inC i j 0, outC i j 1, inC i j 1) = (a, b, c, d) →
      rho h i j = normalizedBlockFactor a b h * normalizedBlockFactor c d h := by
    intro i j a b c d hT
    simp only [Prod.mk.injEq] at hT
    rw [rho_eval, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r 0 1 2 0 0 1 (T 0 1)]; rw [n20, n01]; ring
  · rw [r 0 2 1 0 1 0 (T 0 2)]; rw [n10]; ring
  · rw [r 0 3 1 1 1 0 (T 0 3)]; rw [n11, n10]; ring
  · rw [r 1 2 1 0 1 1 (T 1 2)]; rw [n10, n11]; ring
  · rw [r 1 3 1 1 1 1 (T 1 3)]; rw [n11]; ring
  · rw [r 2 3 0 1 2 0 (T 2 3)]; rw [n01, n20]; ring
  · rw [r 1 0 2 0 0 1 (T 1 0)]; rw [n20, n01]; ring
  · rw [r 2 0 1 0 1 0 (T 2 0)]; rw [n10]; ring
  · rw [r 3 0 1 1 1 0 (T 3 0)]; rw [n11, n10]; ring
  · rw [r 2 1 1 0 1 1 (T 2 1)]; rw [n10, n11]; ring
  · rw [r 3 1 1 1 1 1 (T 3 1)]; rw [n11]; ring
  · rw [r 3 2 0 1 2 0 (T 3 2)]; rw [n01, n20]; ring

/-! ## Loads on the support and the degree-two coefficient -/

def tLoad (a : Fin 4 → ℝ) (e : TE) : ℝ := ∑ i, if sel i = e then a i else 0

theorem tLoad_sel (a : Fin 4 → ℝ) (i : Fin 4) : tLoad a (sel i) = a i := by
  unfold tLoad
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right (fun h => hji (sel_injective h))
  · simp

theorem tLoad_off (a : Fin 4 → ℝ) (e : TE) (he : e ∉ S27) : tLoad a e = 0 := by
  unfold tLoad
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (fun h => he ((mem_S27 e).2 ⟨i, h⟩))

theorem tLoad_nonneg (a : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) (e : TE) : 0 ≤ tLoad a e :=
  Finset.sum_nonneg fun i _ => by split_ifs; exacts [ha i, le_rfl]

theorem sum_reindex (φ : TE → ℝ) (hφ : ∀ e, e ∉ S27 → φ e = 0) :
    ∑ e, φ e = ∑ i, φ (sel i) := by
  rw [← Finset.sum_subset (Finset.subset_univ S27) (fun e _ he => hφ e he)]
  exact Finset.sum_map _ _ _

theorem sum_tLoad (a : Fin 4 → ℝ) : ∑ e, tLoad a e = ∑ i, a i := by
  rw [sum_reindex (tLoad a) (tLoad_off a)]
  simp only [tLoad_sel]

/-- Every load supported on the four edges is a `tLoad`. -/
theorem eq_tLoad (w : TE → ℝ) (hw : ∀ e, e ∉ S27 → w e = 0) :
    w = tLoad (fun i => w (sel i)) := by
  funext e
  by_cases he : e ∈ S27
  · obtain ⟨i, rfl⟩ := (mem_S27 e).1 he
    rw [tLoad_sel]
  · rw [hw e he, tLoad_off _ e he]

/-- The normalized quadratic form `2 J_2 / m²` of a load `a` on the four edges. -/
def Qf (h : ℝ) (a : Fin 4 → ℝ) : ℝ :=
  2 * (3 / 2 * a 0 * a 1 + a 0 * a 2 + yF h * a 0 * a 3 + yF h * a 1 * a 2 +
    yF h ^ 2 * a 1 * a 3 + 3 / 2 * a 2 * a 3)

theorem coeff_two_load (h : ℝ) (h0 : 0 ≤ h) (a : Fin 4 → ℝ) :
    2 * (generatingPolynomial (physicalWeight n27.toPhysicalIncidence h)
      (physicalOutput n27.toPhysicalIncidence) (tLoad a)).coeff 2 =
      ((3 + h) / 18) ^ 2 * Qf h a := by
  rw [WitnessP8.coeff_two_pairs]
  have hout : ∑ e, ∑ f, (if e = f then 0 else
        inclusionMass (physicalWeight n27.toPhysicalIncidence h)
          (physicalOutput n27.toPhysicalIncidence) {e, f} * (tLoad a e * tLoad a f)) =
      ∑ i, ∑ j, (if sel i = sel j then 0 else
        inclusionMass (physicalWeight n27.toPhysicalIncidence h)
          (physicalOutput n27.toPhysicalIncidence) {sel i, sel j} *
          (tLoad a (sel i) * tLoad a (sel j))) := by
    rw [sum_reindex]
    · apply Finset.sum_congr rfl; intro i _
      rw [sum_reindex]
      intro f hf
      simp [tLoad_off a f hf]
    · intro e he
      apply Finset.sum_eq_zero; intro f _
      simp [tLoad_off a e he]
  have hterm : ∀ i j : Fin 4, (if sel i = sel j then 0 else
      inclusionMass (physicalWeight n27.toPhysicalIncidence h)
        (physicalOutput n27.toPhysicalIncidence) {sel i, sel j} *
        (tLoad a (sel i) * tLoad a (sel j))) =
      if i = j then 0 else ((3 + h) / 18) ^ 2 * rho h i j * (a i * a j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : sel i ≠ sel j := fun hh => hij (sel_injective hh)
      rw [ite_eq_right hne, ite_eq_right hij, pair_inclusion h h0 i j hij, tLoad_sel, tLoad_sel]
  rw [hout, Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm i j))]
  obtain ⟨r01, r02, r03, r12, r13, r23, r10, r20, r30, r21, r31, r32⟩ := rho_vals h h0
  simp +decide only [Fin.sum_univ_four, Fin.isValue,
    ↓reduceIte, r01, r02, r03, r12, r13, r23, r10, r20, r30, r21, r31, r32, Qf]
  ring

/-- **Lower bound for any auxiliary bound on `n27`:** `U (∑ a)² ≥ Q(a)` for every nonnegative
load `a` on the four-edge support. -/
theorem aux_lower (u U : ℝ) (hu : 0 ≤ u) (hU : AuxiliaryBound n27.toPhysicalIncidence u 2 U)
    (a : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) : Qf u a ≤ (∑ i, a i) ^ 2 * U := by
  have h := auxiliary_bound_all_weights _ u 2 U hU (tLoad a) (tLoad_nonneg a ha)
  have hc := coeff_two_load u hu a
  rw [sum_tLoad] at h
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hf, hc] at h
  have hm : 0 < ((3 + u) / 18) ^ 2 := by positivity
  have e : ((3 + u) / 18 * ∑ i, a i) ^ 2 * U = ((3 + u) / 18) ^ 2 * ((∑ i, a i) ^ 2 * U) := by ring
  rw [e] at h
  exact le_of_mul_le_mul_left h hm

/-! ## The bridge inequality at `λ = 1` -/

def aOne : Fin 4 → ℝ := ![1, 7 / 6, 1, 7 / 6]

/-- **(b)** For every `U` admissible on `n27` at the auxiliary time of `λ = 1`, the bridge product
is at least `0.9562 > C_2(g_f/2) = 0.95412`. -/
theorem bridge27_product_ge (U : ℝ)
    (hU : AuxiliaryBound n27.toPhysicalIncidence (rescueRefinedTime 7 2 1) 2 U) :
    (9562 / 10000 : ℝ) ≤ gateAwareCost 7 2 1 * U := by
  rw [rescueRefinedTime_one] at hU
  have h := aux_lower _ U (by norm_num) hU aOne (by intro i; fin_cases i <;> simp [aOne] <;> norm_num)
  simp only [Qf, yF, degreeTwoParameter, aOne, Fin.sum_univ_four] at h
  norm_num at h
  rw [gateAwareCost_one]
  linarith

theorem bridge27_fails_one :
    ¬ ∃ U, AuxiliaryBound n27.toPhysicalIncidence (rescueRefinedTime 7 2 1) 2 U ∧
      gateAwareCost 7 2 1 * U ≤ degreeProfile ((1147 / 12500 : ℝ) / 2) 2 := by
  rintro ⟨U, hU, hle⟩
  have := bridge27_product_ge U hU
  rw [degreeProfile_gf_two] at hle
  linarith

/-- **The generic bridge is false** at `g_f = 1147/12500` (the rows `(s, d) = (2, 7)` must be
treated separately, as `BridgeAssembly27` does). -/
theorem not_bridgeRescue : ¬ BridgeRescue.{0} (1147 / 12500) := by
  intro hB
  obtain ⟨U, hU, hle⟩ := hB TE TB TR n27 7 2 (by simp) (by norm_num) (by norm_num) (by simp)
    (by norm_num) (by simp) (by norm_num) (by simp) 1 (by norm_num) (by norm_num)
  have hcard : ((Fintype.card TB : ℕ) : ℝ) = 2 := by simp
  have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcard] at hle
  rw [h7, h2] at hU
  rw [h7] at hle
  exact bridge27_fails_one ⟨U, hU, hle⟩

/-! ## The threshold: `0.664 < λ* < 0.665` -/

def a665 : Fin 4 → ℝ := ![1, 116913 / 100000, 1, 116913 / 100000]

/-- **(c)** The bridge inequality already fails on `n27` at `λ = 0.665`. -/
theorem bridge27_fails_665 :
    ¬ ∃ U, AuxiliaryBound n27.toPhysicalIncidence (rescueRefinedTime 7 2 (133 / 200)) 2 U ∧
      gateAwareCost 7 2 (133 / 200) * U ≤ degreeProfile ((1147 / 12500 : ℝ) / 2) 2 := by
  rintro ⟨U, hU, hle⟩
  rw [rescueRefinedTime_665] at hU
  have h := aux_lower _ U (by norm_num) hU a665 (by intro i; fin_cases i <;> simp [a665] <;> norm_num)
  simp only [Qf, yF, degreeTwoParameter, a665, Fin.sum_univ_four] at h
  norm_num at h
  rw [gateAwareCost_665, degreeProfile_gf_two] at hle
  linarith

/-- **(c)** On the four-edge support the bridge inequality holds at `λ = 0.664`: the constant
`U = 0.933995` bounds `2 J_2(w)/Λ(w)²` of the auxiliary law for every load `w` on the support
(of any sign), and `gateAwareCost 7 2 0.664 · U ≤ C_2(g_f/2)`. -/
theorem bridge27_support_holds_664 :
    ∃ U : ℝ, (∀ w : TE → ℝ, (∀ e, e ∉ S27 → w e = 0) →
        2 * (generatingPolynomial (physicalWeight n27.toPhysicalIncidence (rescueRefinedTime 7 2 (83 / 125)))
          (physicalOutput n27.toPhysicalIncidence) w).coeff 2 ≤
        ((3 + rescueRefinedTime 7 2 (83 / 125)) / 18 * ∑ e, w e) ^ 2 * U) ∧
      gateAwareCost 7 2 (83 / 125) * U ≤ degreeProfile ((1147 / 12500 : ℝ) / 2) 2 := by
  refine ⟨933995 / 1000000, ?_, ?_⟩
  · intro w hw
    rw [eq_tLoad w hw, rescueRefinedTime_664, coeff_two_load _ (by norm_num), sum_tLoad]
    set a : Fin 4 → ℝ := fun i => w (sel i)
    have key : Qf (149734 / 176141) a ≤ (∑ i, a i) ^ 2 * (933995 / 1000000) := by
      simp only [Qf, yF, degreeTwoParameter, Fin.sum_univ_four]
      nlinarith [sq_nonneg ((a 0 + a 2) + (-50346900557 / 58863349443) * (a 1 + a 3)),
        sq_nonneg (a 1 + a 3), sq_nonneg ((a 0 - a 2) + (-528423 / 1356314) * (a 1 - a 3)),
        sq_nonneg (a 1 - a 3)]
    have hm : 0 ≤ ((3 + 149734 / 176141 : ℝ) / 18) ^ 2 := by positivity
    have e : ((3 + 149734 / 176141 : ℝ) / 18 * ∑ i, a i) ^ 2 * (933995 / 1000000) =
        ((3 + 149734 / 176141 : ℝ) / 18) ^ 2 * ((∑ i, a i) ^ 2 * (933995 / 1000000)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left key hm
  · rw [gateAwareCost_664, degreeProfile_gf_two]; norm_num

end PoissonReserve.Paper1.SectionFour
