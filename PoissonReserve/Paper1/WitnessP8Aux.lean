module

public import PoissonReserve.Paper1.WitnessP8Net
public import PoissonReserve.DegreeTwoRedirection
public import PoissonReserve.RescueProfileFromMajorants
public import PoissonReserve.Paper1.Interface

/-!
# P8: the exact degree-two witness for the auxiliary law `V_1` (R028 §3)

For the auxiliary (unmarked) physical law `V_h = physicalWeight net h` the pair inclusions
factor into local block factors.  At `h = 1`, with empty pins, the normalized pair ratio
`q_{ef}/p²` is a product of `3/2` (two outputs of one block), `9/8` (an output and an input
of one block) and `15/16` (two inputs of one block): `pairRatio_one`.

On the sixteen selected edges of the eight-block network with the R028 load
`w = (208,208,198,198,156,156,156,156,97,…,97)` (that is `29·M⁻¹1`), every row sum
`∑_{f ≠ e} ρ(e,f) w_f` equals `2183 = 2212 - 29` (`rowSum_rho`), with `∑ w = 2212 = 8·D₀·29`
and `D₀ = 553/58`.  Hence `2 J_2(w) = (1 - 29/2212) Λ(w)²` exactly
(`aux_degree_two_exact`), i.e. `j! J_j ≤ Λ^j C_j(g/8)` fails at `j = 2` as soon as
`g > 58/553` (`aux_not_reserve`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.WitnessP8
open R019 R018

/-! ## Degree two as a sum over ordered pairs -/

theorem sum_powersetCard_two {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Finset ι → ℝ) :
    ∑ s ∈ (Finset.univ : Finset ι).powersetCard 2, G s =
      (1/2) * ∑ e, ∑ f, (if e = f then 0 else G {e, f}) := by
  set D : Finset (ι × ι) := (Finset.univ ×ˢ Finset.univ).filter (fun x => x.1 ≠ x.2) with hD
  have key : ∑ e, ∑ f, (if e = f then 0 else G {e, f}) = ∑ x ∈ D, G {x.1, x.2} := by
    rw [hD, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro f _
    by_cases hef : e = f <;> simp [hef]
  have hmaps : ∀ x ∈ D, ({x.1, x.2} : Finset ι) ∈ (Finset.univ : Finset ι).powersetCard 2 := by
    intro x hx
    have hne : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
    simp [Finset.mem_powersetCard, Finset.card_pair hne]
  have hfib := Finset.sum_fiberwise_of_maps_to' (s := D)
    (t := (Finset.univ : Finset ι).powersetCard 2) (g := fun x : ι × ι => ({x.1, x.2} : Finset ι))
    hmaps G
  have hcard : ∀ s ∈ (Finset.univ : Finset ι).powersetCard 2,
      ∑ x ∈ D with ({x.1, x.2} : Finset ι) = s, G s = 2 * G s := by
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    have hf : D.filter (fun x => ({x.1, x.2} : Finset ι) = {a, b}) = {(a, b), (b, a)} := by
      ext x
      simp only [hD, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, hx⟩
        have h1 : x.1 ∈ ({a, b} : Finset ι) := hx ▸ by simp
        have h2 : x.2 ∈ ({a, b} : Finset ι) := hx ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
        · exact absurd (h1.trans h2.symm) hne
      · rintro (rfl | rfl)
        · exact ⟨hab, rfl⟩
        · exact ⟨Ne.symm hab, Finset.pair_comm b a⟩
    rw [hf, Finset.sum_pair (by simp [hab])]
    ring
  rw [key, ← hfib, Finset.sum_congr rfl hcard, ← Finset.mul_sum]
  ring

theorem coeff_two_pairs {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (μ : Ω → ℝ) (M : Ω → Finset ι) (w : ι → ℝ) :
    (generatingPolynomial μ M w).coeff 2 =
      (1/2) * ∑ e, ∑ f, (if e = f then 0 else inclusionMass μ M {e, f} * (w e * w f)) := by
  rw [generatingPolynomial_coeff, homogeneousMoment_inclusions,
    sum_powersetCard_two (fun s => inclusionMass μ M s * monomial s w)]
  congr 1
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro f _
  by_cases hef : e = f
  · simp [hef]
  · simp [hef, monomial, Finset.prod_pair hef]

/-! ## Pair inclusions of the auxiliary law -/

section Pairs
variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem redirectionInclusion_empty (net : RedirectionIncidence E B) (h : ℝ) :
    redirectionInclusion net h ∅ = 1 := by
  rw [redirectionInclusion_factorization]
  simp [inclusionPrefactor, outgoingEdges, incomingEdges, blockFactor]

theorem redirectionInclusion_pair (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (e f : E) :
    redirectionInclusion net h {e, f} = ((3+h)/18)^2 * globalConditionalRatio net h ∅ e f := by
  unfold globalConditionalRatio
  simp only [Finset.insert_empty]
  rw [redirectionInclusion_empty, redirectionInclusion_singleton, redirectionInclusion_singleton]
  have hp : (3+h)/18 ≠ 0 := by positivity
  field_simp

/-- Source-block part of the pair ratio at `h = 1`. -/
def srcPart {B : Type*} [DecidableEq B] (se sf : B) (rf : Option B) : ℝ :=
  if sf = se then 3/2 else if rf = some se then 9/8 else 1

/-- Requester-block part of the pair ratio at `h = 1`. -/
def reqPart {B : Type*} [DecidableEq B] (re : Option B) (sf : B) (rf : Option B) : ℝ :=
  match re with
  | none => 1
  | some b => if sf = b then 9/8 else if rf = some b then 15/16 else 1

/-- Normalized pair ratio at `h = 1` with no pins: `3/2` for two outputs of one block,
`9/8` for an output and an input of one block, `15/16` for two inputs of one block. -/
def pairFactor (net : RedirectionIncidence E B) (e f : E) : ℝ :=
  srcPart (net.source e) (net.source f) (net.requester f) *
    reqPart (net.requester e) (net.source f) (net.requester f)

theorem pairRatio_one (net : RedirectionIncidence E B) (e f : E) (hef : e ≠ f) :
    globalConditionalRatio net 1 ∅ e f = pairFactor net e f := by
  have he : e ∉ (∅ : Finset E) := Finset.notMem_empty e
  have hf : f ∉ (∅ : Finset E) := Finset.notMem_empty f
  cases hreq : net.requester e with
  | none =>
      rw [globalConditionalRatio_private net 1 (by norm_num) ∅ e f he hf hef hreq,
        sourcePairFactor_exact net 1 (by norm_num) ∅ e f he hf hef]
      unfold sourcePairFactor pairFactor srcPart reqPart
      simp only [hreq, empty_blockPinType]
      split_ifs <;> norm_num [conditionalOO, conditionalOI]
  | some b =>
      rw [globalConditionalRatio_shared_factors net 1 (by norm_num) ∅ e f he hf hef b hreq]
      unfold sourcePairFactor requesterPairFactor pairFactor srcPart reqPart
      simp only [hreq, empty_blockPinType]
      split_ifs <;> norm_num [conditionalOO, conditionalOI, conditionalII]

end Pairs

/-! ## The witness pair ratios and load -/

/-- Pair ratio `ρ(i,j)` of the selected edges, over any field. -/
def rhoK (K : Type*) [Field K] (i j : Fin 16) : K :=
  (if srcW j = srcW i then 3/2 else if reqW j = some (srcW i) then 9/8 else 1) *
  (match reqW i with
    | none => 1
    | some b => if srcW j = b then 9/8 else if reqW j = some b then 15/16 else 1)

/-- The same ratio, written over `ℝ`. -/
def rhoR (i j : Fin 16) : ℝ := srcPart (srcW i) (srcW j) (reqW j) * reqPart (reqW i) (srcW j) (reqW j)

/-- The R028 inverse load scaled by 29: reverse edges, edges to branching blocks,
edges to leaves, private edges. -/
def aK (K : Type*) [Field K] (i : Fin 16) : K :=
  if i.val < 2 then 208 else if i.val < 4 then 198 else if i.val < 8 then 156 else 97

theorem rowSum_rho_rat : ∀ i : Fin 16,
    ∑ j, (if i = j then 0 else rhoK ℚ i j * aK ℚ j) = 2183 := by
  decide +kernel

theorem sum_aK_rat : ∑ i, aK ℚ i = 2212 := by decide +kernel

theorem rhoK_cast (i j : Fin 16) : ((rhoK ℚ i j : ℚ) : ℝ) = rhoR i j := by
  unfold rhoK rhoR srcPart reqPart
  cases reqW i <;> simp only [] <;> split_ifs <;> norm_num

theorem aK_cast (i : Fin 16) : ((aK ℚ i : ℚ) : ℝ) = aK ℝ i := by
  unfold aK
  split_ifs <;> norm_num

theorem rowSum_rho (i : Fin 16) :
    ∑ j, (if i = j then 0 else rhoR i j * aK ℝ j) = 2183 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (rowSum_rho_rat i)
  simp only [Rat.cast_sum] at h
  have h2 : ∑ j, (if i = j then 0 else rhoR i j * aK ℝ j) =
      ∑ j, (((if i = j then 0 else rhoK ℚ i j * aK ℚ j : ℚ)) : ℝ) := by
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp [rhoK_cast, aK_cast]
  rw [h2, h]; norm_num

theorem sum_aK : ∑ i, aK ℝ i = 2212 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) sum_aK_rat
  simp only [Rat.cast_sum, aK_cast] at h
  rw [h]; norm_num

theorem aK_nonneg (i : Fin 16) : 0 ≤ aK ℝ i := by
  unfold aK; split_ifs <;> norm_num

/-- The auxiliary pair inclusions on the support, at `h = 1`. -/
theorem aux_pair_inclusion (i j : Fin 16) (hij : i ≠ j) :
    inclusionMass (physicalWeight wNet.toPhysicalIncidence 1)
      (physicalOutput wNet.toPhysicalIncidence) {wEdge i, wEdge j} = (2/9)^2 * rhoR i j := by
  let e' : wSupport := ⟨wEdge i, (mem_wSupport _).2 ⟨i, rfl⟩⟩
  let f' : wSupport := ⟨wEdge j, (mem_wSupport _).2 ⟨j, rfl⟩⟩
  have hne : e' ≠ f' := fun h => hij (wEdge_injective (congrArg Subtype.val h))
  have himg : ({e', f'} : Finset wSupport).image Subtype.val = {wEdge i, wEdge j} := by
    simp [e', f', Finset.image_insert]
  rw [← himg]
  change physicalInclusion _ 1 _ = _
  rw [physicalInclusion_image, physicalRestriction_inclusion _ _ wSupport_compatible,
    redirectionInclusion_pair _ 1 (by norm_num) e' f', pairRatio_one _ e' f' hne]
  norm_num
  rfl

/-! ## The load on all 48 edges -/

/-- The witness load: `aK i` on the selected edge `wEdge i`, zero elsewhere. -/
def wLoad (e : WE) : ℝ := ∑ i, if wEdge i = e then aK ℝ i else 0

theorem wLoad_edge (i : Fin 16) : wLoad (wEdge i) = aK ℝ i := by
  unfold wLoad
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact if_neg (fun h => hji (wEdge_injective h))
  · simp

theorem wLoad_off (e : WE) (he : e ∉ wSupport) : wLoad e = 0 := by
  unfold wLoad
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (fun h => he ((mem_wSupport e).2 ⟨i, h⟩))

theorem wLoad_nonneg (e : WE) : 0 ≤ wLoad e :=
  Finset.sum_nonneg fun i _ => by split_ifs; exacts [aK_nonneg i, le_rfl]

theorem sum_reindex (φ : WE → ℝ) (hφ : ∀ e, e ∉ wSupport → φ e = 0) :
    ∑ e, φ e = ∑ i, φ (wEdge i) := by
  rw [← Finset.sum_subset (Finset.subset_univ wSupport) (fun e _ he => hφ e he)]
  exact Finset.sum_map _ _ _

theorem sum_wLoad : ∑ e, wLoad e = 2212 := by
  rw [sum_reindex wLoad wLoad_off]
  simp only [wLoad_edge]
  exact sum_aK

/-- Degree two of the auxiliary law at the witness: `2 J_2(w) = (2/9)² · 2212 · 2183`. -/
theorem aux_coeff_two :
    (generatingPolynomial (physicalWeight wNet.toPhysicalIncidence 1)
      (physicalOutput wNet.toPhysicalIncidence) wLoad).coeff 2 =
      (1/2) * (2/9)^2 * (2212 * 2183) := by
  rw [coeff_two_pairs]
  have hout : ∑ e, ∑ f, (if e = f then 0 else inclusionMass (physicalWeight wNet.toPhysicalIncidence 1)
        (physicalOutput wNet.toPhysicalIncidence) {e, f} * (wLoad e * wLoad f)) =
      ∑ i, ∑ j, (if wEdge i = wEdge j then 0 else
        inclusionMass (physicalWeight wNet.toPhysicalIncidence 1)
          (physicalOutput wNet.toPhysicalIncidence) {wEdge i, wEdge j} *
          (wLoad (wEdge i) * wLoad (wEdge j))) := by
    rw [sum_reindex]
    · apply Finset.sum_congr rfl; intro i _
      rw [sum_reindex]
      intro f hf
      simp [wLoad_off f hf]
    · intro e he
      apply Finset.sum_eq_zero; intro f _
      simp [wLoad_off e he]
  have hterm : ∀ i j : Fin 16, (if wEdge i = wEdge j then 0 else
      inclusionMass (physicalWeight wNet.toPhysicalIncidence 1)
        (physicalOutput wNet.toPhysicalIncidence) {wEdge i, wEdge j} *
        (wLoad (wEdge i) * wLoad (wEdge j))) =
      (2/9)^2 * aK ℝ i * (if i = j then 0 else rhoR i j * aK ℝ j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : wEdge i ≠ wEdge j := fun h => hij (wEdge_injective h)
      rw [ite_eq_right hne, ite_eq_right hij, aux_pair_inclusion i j hij, wLoad_edge, wLoad_edge]
      ring
  have hsum : ∑ i, ∑ j, (2/9 : ℝ)^2 * aK ℝ i * (if i = j then 0 else rhoR i j * aK ℝ j) =
      (2/9)^2 * 2183 * 2212 := by
    calc _ = ∑ i, ((2/9 : ℝ)^2 * 2183) * aK ℝ i := by
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.mul_sum, rowSum_rho]; ring
      _ = _ := by rw [← Finset.mul_sum, sum_aK]
  rw [hout, Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm i j)), hsum]
  ring

theorem aux_intensity :
    lawIntensity (physicalWeight wNet.toPhysicalIncidence 1)
      (physicalOutput wNet.toPhysicalIncidence) wLoad = (2/9) * 2212 := by
  unfold lawIntensity
  simp only [physical_marginal]
  rw [← Finset.mul_sum, sum_wLoad]
  norm_num

/-- **P8, auxiliary law.** At the witness load the degree-two factorial moment of `V_1` on the
eight-block network is exactly `(1 - (58/553)/8) Λ²`: the normalized degree-two reserve is
`58/553`, i.e. `2 J_2 = Λ² C_2(γ)` with `γ s = 58/553`, `s = 8`. -/
theorem aux_degree_two_exact :
    2 * (generatingPolynomial (physicalWeight wNet.toPhysicalIncidence 1)
      (physicalOutput wNet.toPhysicalIncidence) wLoad).coeff 2 =
      lawIntensity (physicalWeight wNet.toPhysicalIncidence 1)
        (physicalOutput wNet.toPhysicalIncidence) wLoad ^ 2 * (1 - (58/553) / 8) := by
  rw [aux_coeff_two, aux_intensity]
  norm_num

theorem degreeProfile_two (γ : ℝ) : degreeProfile γ 2 = 1 - γ := by
  simp [degreeProfile, Finset.prod_range_succ]

/-- **P8, auxiliary law.** For `V_1` on the witness network (`s = 8` blocks) no reserve
`g/s` with `g > 58/553` holds, whatever the rank `r ≥ 2`. -/
theorem aux_not_reserve (g : ℝ) (hg : 58/553 < g) (r : ℕ) (hr : 2 ≤ r) :
    ¬ FactorialReserve (physicalWeight wNet.toPhysicalIncidence 1)
      (physicalOutput wNet.toPhysicalIncidence) (g / 8) r := by
  intro hR
  have hp := hR.profile wLoad wLoad_nonneg 2 hr
  rw [degreeProfile_two, aux_coeff_two, aux_intensity] at hp
  norm_num at hp
  linarith

end PoissonReserve.Paper1.WitnessP8
