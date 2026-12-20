module

public import PoissonReserve.Paper1.WitnessP8

/-!
# P8 in every universe

`redirectionReserve_le_ceiling` and `optimal_common_constant_interval` are stated for
`RedirectionReserve.{0}`.  Here the eight-block witness is transported to `ULift.{u}` types
along equivalences, which gives the ceiling `g ≤ 58/553` for `RedirectionReserve.{u}` and the
interval `18351/200000 ≤ g* ≤ 58/553` for the universe-`u` set of common constants.

Only the auxiliary physical law has to be transported (`physical_coeff_transport`); the marked
law is handled by the generic lemmas `markedRedirection_coeff_ge` and
`markedRedirection_marginal_exact`, which hold for every network.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.WitnessP8Univ
open R019 R018 WitnessP8

/-! ## Transport of finite laws -/

theorem generatingPolynomial_transport {ι ι' Ω Ω' : Type*} [DecidableEq ι] [DecidableEq ι']
    [Fintype Ω] [Fintype Ω'] (eΩ : Ω ≃ Ω') (eι : ι ≃ ι') (μ : Ω → ℝ) (M : Ω → Finset ι)
    (μ' : Ω' → ℝ) (M' : Ω' → Finset ι') (hμ : ∀ ω, μ' (eΩ ω) = μ ω)
    (hM : ∀ ω, M' (eΩ ω) = (M ω).map eι.toEmbedding) (w : ι → ℝ) :
    generatingPolynomial μ' M' (fun i => w (eι.symm i)) = generatingPolynomial μ M w := by
  unfold generatingPolynomial
  rw [← Equiv.sum_comp eΩ]
  apply Finset.sum_congr rfl
  intro ω _
  rw [hμ, hM, Finset.prod_map]
  simp

/-! ## Transport of physical incidences -/

section Transport
variable {E B R E' B' R' : Type*} (eE : E ≃ E') (eB : B ≃ B') (eR : R ≃ R')

theorem map_eq_some_iff' (x : Option B) (b : B') :
    x.map eB = some b ↔ x = some (eB.symm b) := by
  rw [show some b = (some (eB.symm b)).map eB by simp]
  exact (Option.map_injective eB.injective).eq_iff

/-- A physical incidence carried along equivalences of edges, blocks and rows. -/
def transportPhys (net : PhysicalIncidence E B R) : PhysicalIncidence E' B' R' where
  source e := eB (net.source (eE.symm e))
  requester e := (net.requester (eE.symm e)).map eB
  column e := net.column (eE.symm e)
  slot b e := net.slot (eB.symm b) (eE.symm e)
  row e := eR (net.row (eE.symm e))
  label e := net.label (eE.symm e)
  rowShared r := net.rowShared (eR.symm r)
  noLoop e := by
    intro h
    rw [map_eq_some_iff', Equiv.symm_apply_apply] at h
    exact net.noLoop _ h
  requesterShared e := by
    simp only [Option.isSome_map, Equiv.symm_apply_apply]
    exact net.requesterShared _
  labelSameSource e f hr hs :=
    net.labelSameSource _ _ (eR.injective hr) (eB.injective hs)
  labelDistinctSource e f hr hs :=
    net.labelDistinctSource _ _ (eR.injective hr) (fun h => hs (congrArg eB h))
  otherRequester e f hr hs := by
    rw [net.otherRequester _ _ (eR.injective hr) (fun h => hs (congrArg eB h))]
    rfl
  requesterSameSource e f hr hs := by
    rw [net.requesterSameSource _ _ (eR.injective hr) (eB.injective hs)]
  rowSlot b e f he hf := by
    simp only [← Equiv.eq_symm_apply, map_eq_some_iff'] at he hf
    rw [net.rowSlot _ _ _ he hf, eR.injective.eq_iff]
  edge_ext e f hs hc hr :=
    eE.symm.injective (net.edge_ext _ _ (eB.injective hs) hc (eR.injective hr))

/-- A complete physical incidence carried along equivalences. -/
def transportNet (net : CompletePhysicalIncidence E B R) : CompletePhysicalIncidence E' B' R' where
  toPhysicalIncidence := transportPhys eE eB eR net.toPhysicalIncidence
  complete b r c := by
    obtain ⟨e, h1, h2, h3⟩ := net.complete (eB.symm b) r c
    refine ⟨eE e, ?_, ?_, ?_⟩
    · show eB (net.source (eE.symm (eE e))) = b
      rw [Equiv.symm_apply_apply, h1, Equiv.apply_symm_apply]
    · show net.slot (eB.symm b) (eE.symm (eE e)) = r
      rw [Equiv.symm_apply_apply, h2]
    · show net.column (eE.symm (eE e)) = c
      rw [Equiv.symm_apply_apply, h3]

/-- The equivalence of physical sample spaces. -/
def sampleEquiv : PhysicalSample B R ≃ PhysicalSample B' R' :=
  Equiv.prodCongr (eB.arrowCongr (Equiv.refl _)) (eR.arrowCongr (Equiv.refl _))

variable [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B] [DecidableEq R]
  [Fintype E'] [Fintype B'] [Fintype R'] [DecidableEq E'] [DecidableEq B'] [DecidableEq R']

theorem physicalWeight_transport (net : PhysicalIncidence E B R) (h : ℝ) (ω : PhysicalSample B R) :
    physicalWeight (transportPhys eE eB eR net) h (sampleEquiv eB eR ω) = physicalWeight net h ω := by
  unfold physicalWeight injectionProductWeight productChoiceWeight
  congr 1
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_congr eB]
  · exact Fintype.prod_equiv eR.symm _ _ (fun r => rfl)

theorem physicalOmittedAt_transport (net : PhysicalIncidence E B R) (u : B → InjectionState)
    (e : E') :
    physicalOmittedAt (transportPhys eE eB eR net) (fun b => u (eB.symm b)) e =
      physicalOmittedAt net u (eE.symm e) := by
  unfold physicalOmittedAt
  cases hq : net.requester (eE.symm e) with
  | none => simp [transportPhys, hq]
  | some b => simp [transportPhys, hq]

theorem physicalOutput_transport (net : PhysicalIncidence E B R) (ω : PhysicalSample B R) :
    physicalOutput (transportPhys eE eB eR net) (sampleEquiv eB eR ω) =
      (physicalOutput net ω).map eE.toEmbedding := by
  ext e
  simp only [physicalOutput, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold physicalEdgeSelected
  have hω : (sampleEquiv eB eR ω).1 = fun b => ω.1 (eB.symm b) := rfl
  rw [hω, physicalOmittedAt_transport]
  simp [transportPhys, sampleEquiv]

theorem physical_coeff_transport [hΩ : Fintype (PhysicalSample B R)]
    [hΩ' : Fintype (PhysicalSample B' R')] (net : PhysicalIncidence E B R) (h : ℝ) (w : E → ℝ)
    (j : ℕ) :
    (generatingPolynomial (physicalWeight (transportPhys eE eB eR net) h)
      (physicalOutput (transportPhys eE eB eR net)) (fun e => w (eE.symm e))).coeff j =
    (generatingPolynomial (physicalWeight net h) (physicalOutput net) w).coeff j := by
  rw [generatingPolynomial_transport (sampleEquiv eB eR) eE _ _ _ _
    (physicalWeight_transport eE eB eR net h) (physicalOutput_transport eE eB eR net) w]

end Transport

/-- A vertex embedding carried along equivalences. -/
def transportEmb {B R V B' R' V' : Type*} (eB : B ≃ B') (eR : R ≃ R') (eV : V ≃ V')
    (emb : PhysicalVertexEmbedding B R V) : PhysicalVertexEmbedding B' R' V' where
  rowVertex := (eR.symm.toEmbedding.trans emb.rowVertex).trans eV.toEmbedding
  columnVertex :=
    ((Equiv.prodCongr eB.symm (Equiv.refl Bool)).toEmbedding.trans emb.columnVertex).trans
      eV.toEmbedding
  disjoint r b t h := emb.disjoint (eR.symm r) (eB.symm b) t (eV.injective h)

theorem bankState_transport {V V' : Type*} (eV : V ≃ V') (h : Nonempty (BankState V)) :
    Nonempty (BankState V') := by
  obtain ⟨σ, hinv, hne⟩ := h
  refine ⟨⟨fun v => eV (σ (eV.symm v)), ?_, ?_⟩⟩
  · intro v
    simp [hinv (eV.symm v)]
  · intro v hv
    apply hne (eV.symm v)
    have := congrArg eV.symm hv
    simpa using this

/-! ## The ceiling in every universe -/

/-- The degree-two coefficient of the transported auxiliary law (generic target types). -/
theorem aux_coeff_two_transport {E' B' R' : Type*} [Fintype E'] [Fintype B'] [Fintype R']
    [DecidableEq E'] [DecidableEq B'] [DecidableEq R'] [Fintype (PhysicalSample B' R')]
    (eE : WE ≃ E') (eB : WB ≃ B') (eR : WR ≃ R') :
    (generatingPolynomial (physicalWeight (transportPhys eE eB eR wNet.toPhysicalIncidence) 1)
      (physicalOutput (transportPhys eE eB eR wNet.toPhysicalIncidence))
      (fun e => wLoad (eE.symm e))).coeff 2 = (1/2) * (2/9)^2 * (2212 * 2183) :=
  (physical_coeff_transport eE eB eR wNet.toPhysicalIncidence 1 wLoad 2).trans aux_coeff_two

/-- The witness inequality on any transported copy of the eight-block network: the reserve
`g/s` at `j = 2` forces `(1 - 512/d) J_2^{V_1} ≤ Λ_d²/2 · (1 - g/8)`. -/
theorem witness_transport_bound {E' B' R' V' : Type*} [Fintype E'] [Fintype B'] [Fintype R']
    [Fintype V'] [DecidableEq E'] [DecidableEq B'] [DecidableEq R'] [DecidableEq V']
    [Nonempty (BankState V')] (eE : WE ≃ E') (eB : WB ≃ B') (eR : WR ≃ R') (d : ℕ)
    (hd31 : 31 ≤ d) (hd512 : 512 < d) (eV : Fin (d+1) ≃ V') (g : ℝ)
    (hF : FactorialReserve
      (markedRedirectionWeight (transportNet eE eB eR wNet) (transportEmb eB eR eV (wEmb d hd31)) 1)
      (markedRedirectionPathOutput (transportNet eE eB eR wNet)
        (transportEmb eB eR eV (wEmb d hd31)))
      (g / Fintype.card B') (2 * Fintype.card B')) :
    (1 - 512 / (d : ℝ)) * ((1/2) * (2/9)^2 * (2212 * 2183)) ≤
      (R016.redirectionMarginal (d : ℝ) 1 * 2212) ^ 2 / 2 * (1 - g/8) := by
  have hcB : Fintype.card B' = 8 := by rw [← Fintype.card_congr eB]; simp
  have hcV : Fintype.card V' = d + 1 := by rw [← Fintype.card_congr eV]; simp
  have hw' : ∀ e, 0 ≤ wLoad (eE.symm e) := fun e => wLoad_nonneg _
  have hp := hF.profile (fun e => wLoad (eE.symm e)) hw' 2 (by rw [hcB]; norm_num)
  have hsum : ∑ e, wLoad (eE.symm e) = 2212 := by
    rw [← sum_wLoad]
    exact Equiv.sum_comp eE.symm wLoad
  have hint : lawIntensity
      (markedRedirectionWeight (transportNet eE eB eR wNet) (transportEmb eB eR eV (wEmb d hd31)) 1)
      (markedRedirectionPathOutput (transportNet eE eB eR wNet)
        (transportEmb eB eR eV (wEmb d hd31))) (fun e => wLoad (eE.symm e)) =
      R016.redirectionMarginal (d : ℝ) 1 * 2212 := by
    unfold lawIntensity
    simp only [markedRedirection_marginal_exact, hcV]
    rw [← Finset.mul_sum, hsum]
    push_cast; ring_nf
  have hd0 : (0 : ℝ) < d := by positivity
  have hV2 : 2 ≤ Fintype.card V' := by rw [hcV]; omega
  have hc : ((2 : ℕ) : ℝ) * 2 ^ Fintype.card B' / ((Fintype.card V' : ℝ) - 1) = 512 / d := by
    rw [hcB, hcV]; push_cast; ring
  have hlt : ((2 : ℕ) : ℝ) * 2 ^ Fintype.card B' / ((Fintype.card V' : ℝ) - 1) < 1 := by
    rw [hc, div_lt_one hd0]; exact_mod_cast hd512
  have hge := markedRedirection_coeff_ge (transportNet eE eB eR wNet)
    (transportEmb eB eR eV (wEmb d hd31)) 1 (by norm_num) hV2 2 hlt _ hw'
  have haux : (generatingPolynomial (physicalWeight (transportNet eE eB eR wNet).toPhysicalIncidence 1)
      (physicalOutput (transportNet eE eB eR wNet).toPhysicalIncidence)
      (fun e => wLoad (eE.symm e))).coeff 2 = (1/2) * (2/9)^2 * (2212 * 2183) :=
    aux_coeff_two_transport eE eB eR
  rw [hc, haux] at hge
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hint, hfac, degreeProfile_two, hcB] at hp
  push_cast at hp
  exact hge.trans hp

/-- **P8, ceiling (every universe).** If the marked redirection law has the factorial reserve
`g/s` on every network (types in `Type u`) with `s ∈ I ∋ 8`, then `g ≤ 58/553`. -/
theorem redirectionReserve_le_ceiling_univ.{u} (g : ℝ) (I : Set ℕ) (h8 : 8 ∈ I)
    (hR : RedirectionReserve.{u} g I) : g ≤ 58/553 := by
  by_contra hg
  push Not at hg
  set δ := g/8 - 29/2212 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (512/δ + 512)
  set d := 2*N + 1 with hdN
  have hN512 : 512 < N := by
    have : (512 : ℝ) < N := by have := div_pos (by norm_num : (0:ℝ) < 512) hδpos; linarith
    exact_mod_cast this
  have hd31 : 31 ≤ d := by omega
  have hd512 : 512 < d := by omega
  have hodd : d % 2 = 1 := by omega
  have hdR : (512 : ℝ)/δ < d := by
    have : (N : ℝ) ≤ d := by rw [hdN]; push_cast; linarith
    linarith
  have : Nonempty (BankState (ULift.{u} (Fin (d+1)))) :=
    bankState_transport Equiv.ulift.symm (bankState_nonempty d hodd)
  have hcB : Fintype.card (ULift.{u} WB) = 8 := by simp
  have hcV : Fintype.card (ULift.{u} (Fin (d+1))) = d + 1 := by simp
  have hF := hR (ULift.{u} WE) (ULift.{u} WB) (ULift.{u} WR) (ULift.{u} (Fin (d+1)))
    (transportNet Equiv.ulift.symm Equiv.ulift.symm Equiv.ulift.symm wNet)
    (transportEmb Equiv.ulift.symm Equiv.ulift.symm Equiv.ulift.symm (wEmb d hd31)) d
    hcV (by omega) hodd (by rw [hcB]; norm_num) (by rw [hcB]; exact h8) 1 (by norm_num) le_rfl
  have hchain := witness_transport_bound _ _ _ d hd31 hd512 _ g hF
  have hm := marginal_le (d : ℝ) (by
    have : (31 : ℝ) ≤ d := by exact_mod_cast hd31
    linarith)
  have hd0 : (0 : ℝ) < d := by positivity
  have hcd : 512 / (d : ℝ) < δ := by
    rw [div_lt_iff₀ hd0]
    rw [div_lt_iff₀ hδpos] at hdR
    linarith
  have ht0 : 0 < 512 / (d : ℝ) := by positivity
  have ht1 : 512 / (d : ℝ) < 1 := by
    rw [div_lt_one hd0]; exact_mod_cast hd512
  clear_value d
  set m := R016.redirectionMarginal (d : ℝ) 1
  set t := 512 / (d : ℝ)
  set K : ℝ := (1/2) * (2/9)^2 * 2212 with hK
  have hKpos : 0 < K := by rw [hK]; norm_num
  by_cases hsign : 1 - g/8 ≤ 0
  · have hneg : (m * 2212) ^ 2 / 2 * (1 - g/8) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg _) (by norm_num)) hsign
    have hpos : 0 < (1 - t) * ((1/2) * (2/9)^2 * (2212 * 2183)) := by
      have : 0 < 1 - t := by linarith
      exact mul_pos this (by norm_num)
    linarith
  · push Not at hsign
    have hup : (m * 2212) ^ 2 / 2 * (1 - g/8) ≤ ((2/9) * 2212) ^ 2 / 2 * (1 - g/8) := by
      apply mul_le_mul_of_nonneg_right _ hsign.le
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact pow_le_pow_left₀ (by linarith [hm.1]) (by linarith [hm.2]) 2
    have e1 : (1 - t) * ((1/2) * (2/9)^2 * (2212 * 2183)) = K * ((1 - t) * 2183) := by
      rw [hK]; ring
    have e2 : ((2/9) * 2212) ^ 2 / 2 * (1 - g/8) = K * (2212 * (1 - g/8)) := by
      rw [hK]; ring
    have key : K * ((1 - t) * 2183) ≤ K * (2212 * (1 - g/8)) := by
      rw [← e1, ← e2]; linarith
    have key' := le_of_mul_le_mul_left key hKpos
    rw [hδ] at hcd
    linarith

/-! ## The interval for the optimal common constant in every universe -/

/-- Constants `g` with reserve `g/s` for both marked laws, types in `Type u`. -/
def commonReserveConstantsUniv.{u} : Set ℝ :=
  {g | RescueReserve.{u} g Set.univ ∧ RedirectionReserve.{u} g Set.univ}

theorem paper1Target_mem_univ.{u} : paper1Target ∈ commonReserveConstantsUniv.{u} :=
  paper1_main.{u}

theorem commonReserve_le_univ.{u} (g : ℝ) (hg : g ∈ commonReserveConstantsUniv.{u}) :
    g ≤ 58/553 :=
  redirectionReserve_le_ceiling_univ.{u} g Set.univ (Set.mem_univ 8) hg.2

/-- **P8 (every universe).** `18351/200000 ≤ g* ≤ 58/553` for
`g* = sSup commonReserveConstantsUniv.{u}`. -/
theorem optimal_common_constant_interval_univ.{u} :
    18351/200000 ≤ sSup commonReserveConstantsUniv.{u} ∧
      sSup commonReserveConstantsUniv.{u} ≤ 58/553 := by
  have hbdd : BddAbove commonReserveConstantsUniv.{u} := ⟨58/553, commonReserve_le_univ.{u}⟩
  constructor
  · have h := le_csSup hbdd paper1Target_mem_univ.{u}
    rwa [paper1_gamma] at h
  · exact csSup_le ⟨_, paper1Target_mem_univ.{u}⟩ commonReserve_le_univ.{u}

/-- Consistency check: the universe-`0` instance is the original set. -/
theorem commonReserveConstantsUniv_zero :
    commonReserveConstantsUniv.{0} = commonReserveConstants := rfl

end PoissonReserve.Paper1.WitnessP8Univ

