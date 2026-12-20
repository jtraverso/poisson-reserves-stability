module

public import PoissonReserve.Paper1.GateAwarePhysical
public import PoissonReserve.Paper1.BankCharge
public import PoissonReserve.MarkedRefinedGateMajorant
public import PoissonReserve.MarkedRepairComparison
public import PoissonReserve.RescueCoefficientAlgebra
public import PoissonReserve.RedirectionOptimizedEndpoint
public import PoissonReserve.MarkedPoissonEndpoint

/-!
# P2: transfer from both marked laws to the auxiliary law `V_u`

`markedPath_gate_aware_comparison` is (2) of R025. `rescue_transfer` and `redirection_transfer`
normalize by the exact marginals and pay the bank charge `(1 - A'_d)^{-j}` of R030. The only
hypothesis left is a bound for the auxiliary law, which is the subject of P3–P5.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R020

theorem gateBankFactor_nonneg (d q c : ℝ) (j : ℕ) (hd : 0 < d) (hq : 0 < q) (hc : 0 ≤ c)
    (hphys : 2 * (j : ℝ) ≤ d + 1) : 0 ≤ gateBankFactor d q c j := by
  have h := diffEvalTrunc_mono j _ (rescueBankRho_diffs_nonneg d j hd hphys)
    (gatePoly_nonneg (gateAlpha_bounds (gateTheta q c)).1 (gateTheta_bounds hq hc).1 j)
  simpa [gateBankFactor, diffEvalTrunc] using h

theorem gateBankFactor_zero (d q : ℝ) (j : ℕ) : gateBankFactor d q 0 j = 1 := by
  have hθ : gateTheta q 0 = 0 := by simp [gateTheta]
  unfold gateBankFactor gatePoly
  rw [hθ]
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero, zero_mul,
    add_zero, one_pow, mul_one]
  rw [diffEvalTrunc_eq _ _ _ (by simp), diffEval_one]
  simp [rescueBankRho, bankDenominator]

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

theorem markedInclusion_gate_aware_majorant_n
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (n j : ℕ) (hV : Fintype.card V=2*n) (hn : 3≤n)
    (hj : 2≤j) (hjn : j≤n) (hSj : S.card=j) (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    markedInclusion net emb (2*(n : ℝ)-1) t S ≤
      gateBankFactor (2*(n : ℝ)-1) (repairSurvival (2*(n : ℝ)-1) j) (t/(2*(n : ℝ)-1)) j *
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
        (repairSurvival (2*(n : ℝ)-1) j) (repairHazard (2*(n : ℝ)-1) j)
        (t*rescueRefinedTrigger (2*(n : ℝ)-1) j) (rescuePrivateClock (2*(n : ℝ)-1) t) := by
  have hnR : (3:ℝ)≤n := by exact_mod_cast hn
  have hdR : 5≤2*(n : ℝ)-1 := by linarith
  have hd0 : 0<2*(n : ℝ)-1 := by linarith
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hq := repairSurvival_bounds (2*(n : ℝ)-1) j hdR hjR
  have hq0 : 0<repairSurvival (2*(n : ℝ)-1) j := by linarith
  have hr := (rescuePrivateClock_bounds (2*(n : ℝ)-1) t hdR ht ht1).1
  have hphys : 2*(S.card : ℝ)≤(2*(n : ℝ)-1)+1 := by
    rw [hSj]
    have hh : (j : ℝ)≤n := by exact_mod_cast hjn
    linarith
  have hb := markedInclusion_bank_polynomial_bound net emb S hS n j hV hn hj hjn hSj.le t ht ht1
  have ha := physical_gate_aware_average net S hS (2*(n : ℝ)-1)
    (repairSurvival (2*(n : ℝ)-1) j) t (rescuePrivateClock (2*(n : ℝ)-1) t)
    hd0 hq0 hq.2 ht hr hphys
  unfold physicalRequirementBankAverage at ha
  have hbase : markedInclusion net emb (2*(n : ℝ)-1) t S ≤
      gateBankFactor (2*(n : ℝ)-1) (repairSurvival (2*(n : ℝ)-1) j) (t/(2*(n : ℝ)-1)) S.card *
        physicalRequirementMajorantAverage net S (repairSurvival (2*(n : ℝ)-1) j)
          (t/(2*(n : ℝ)-1)) (rescuePrivateClock (2*(n : ℝ)-1) t) := by
    apply hb.trans
    convert ha using 1
    apply Finset.sum_congr rfl
    intro θ _
    by_cases hu : ∀ e ∈ S,physicalCanonical net θ.1 e <;> simp [hu]
  have htr : t/(2*(n : ℝ)-1)≤t*rescueRefinedTrigger (2*(n : ℝ)-1) j := by
    simpa only [one_div,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left
      (rescueRefinedTrigger_bounds (2*(n : ℝ)-1) j hdR hjR).1 ht
  have hm := physicalRequirementMajorantAverage_mono net S (repairSurvival (2*(n : ℝ)-1) j)
    (t/(2*(n : ℝ)-1)) (t*rescueRefinedTrigger (2*(n : ℝ)-1) j)
    (rescuePrivateClock (2*(n : ℝ)-1) t) hq0.le (div_nonneg ht hd0.le) hr htr
  have hK := gateBankFactor_nonneg (2*(n : ℝ)-1)
    (repairSurvival (2*(n : ℝ)-1) j) (t/(2*(n : ℝ)-1)) S.card hd0 hq0 (div_nonneg ht hd0.le) hphys
  have hfin := hbase.trans (mul_le_mul_of_nonneg_left hm hK)
  rw [physical_requirement_auxiliary_average net S hS] at hfin
  have heq : 1-repairSurvival (2*(n : ℝ)-1) j=repairHazard (2*(n : ℝ)-1) j := by
    unfold repairSurvival
    ring
  simpa only [hSj,heq] using hfin

theorem markedInclusion_gate_aware_majorant
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d) (hodd : d%2=1)
    (hj : 2≤j) (hphys : 2*j≤d+1) (hSj : S.card=j)
    (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    markedInclusion net emb d t S ≤
      gateBankFactor d (repairSurvival d j) (t/d) j *
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
        (repairSurvival d j) (repairHazard d j)
        (t*rescueRefinedTrigger d j) (rescuePrivateClock d t) := by
  let n := (d+1)/2
  have hn : 3≤n := by dsimp [n]; omega
  have hnV : Fintype.card V=2*n := by dsimp [n]; omega
  have hjn : j≤n := by dsimp [n]; omega
  have heqN : 2*n=d+1 := by dsimp [n]; omega
  have heq : 2*(n : ℝ)-1=d := by
    have hh : 2*(n : ℝ)=(d : ℝ)+1 := by exact_mod_cast heqN
    linarith
  simpa only [heq] using
    markedInclusion_gate_aware_majorant_n net emb S hS n j hnV hn hj hjn hSj t ht ht1

/-- **Comparison (2) of R025** for the actual marked rescue law, every degree and time. -/
theorem markedPath_gate_aware_comparison (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d)
    (hodd : d%2=1) (hj : 2≤j) (hphys : 2*j≤d+1) (t : ℝ) (ht : 0≤t) (ht1 : t≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) :
    (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) w).coeff j ≤
      gateBankFactor d (repairSurvival d j) (t/d) j *
        (Real.sqrt (rescueRefinedVariance d j t)*rescueRefinedAlpha d j t)^j *
        (generatingPolynomial (physicalWeight net.toPhysicalIncidence (rescueRefinedTime d j t))
          (physicalOutput net.toPhysicalIncidence) w).coeff j := by
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hphysR : 2*(j:ℝ)≤d+1 := by exact_mod_cast hphys
  apply generatingCoefficient_compare_on_compatible (physicalCompatible net.toPhysicalIncidence)
    (markedPathWeight net emb d t) (markedPathOutput net emb)
    (physicalWeight net.toPhysicalIncidence (rescueRefinedTime d j t))
    (physicalOutput net.toPhysicalIncidence) (markedPath_lawCompatible net emb d t)
    (physical_lawCompatible net.toPhysicalIncidence _) w hw j
  intro S hS hcard
  have hg := rescue_gate_refined_path (restrictIncidence net.toPhysicalIncidence S hS) d j t
    hdR hjR ht ht1
  have hg' : rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
      (repairSurvival d j) (repairHazard d j)
      (t*rescueRefinedTrigger d j) (rescuePrivateClock d t) ≤
      (Real.sqrt (rescueRefinedVariance d j t)*rescueRefinedAlpha d j t)^j *
        inclusionMass (physicalWeight net.toPhysicalIncidence (rescueRefinedTime d j t))
          (physicalOutput net.toPhysicalIncidence) S := by
    simpa only [Fintype.card_coe,hcard,physicalInclusion_restrict_univ] using hg
  have hq := repairSurvival_bounds d j hdR hjR
  have hK := gateBankFactor_nonneg d (repairSurvival d j) (t/d) j (by linarith) (by linarith)
    (div_nonneg ht (by linarith)) hphysR
  have hh := (markedInclusion_gate_aware_majorant net emb S hS d j hV hd hodd hj hphys hcard
    t ht ht1).trans (mul_le_mul_of_nonneg_left hg' hK)
  unfold markedInclusion at hh
  simpa only [mul_assoc] using hh

theorem normalized_transfer (K H α u μ p W J J₀ U : ℝ) (j : ℕ) (hp : 0 < p) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (hα : 0 ≤ α) (hmean : α * u = μ)
    (hcmp : J ≤ K * (H * α) ^ j * J₀) (hbase : (j.factorial : ℝ) * J₀ ≤ (u * W) ^ j * U) :
    (j.factorial : ℝ) * J ≤ (p * W) ^ j * (K * (H * (μ / p)) ^ j) * U := by
  have hf : (0 : ℝ) ≤ j.factorial := Nat.cast_nonneg _
  have hs : 0 ≤ K * (H * α) ^ j := by positivity
  calc _ ≤ (j.factorial : ℝ) * (K * (H * α) ^ j * J₀) := mul_le_mul_of_nonneg_left hcmp hf
    _ = K * (H * α) ^ j * ((j.factorial : ℝ) * J₀) := by ring
    _ ≤ K * (H * α) ^ j * ((u * W) ^ j * U) := mul_le_mul_of_nonneg_left hbase hs
    _ = K * ((H * α) * (u * W)) ^ j * U := by rw [mul_pow (H * α)]; ring
    _ = K * ((p * W) * (H * (μ / p))) ^ j * U := by
      congr 3
      rw [← hmean]; field_simp
    _ = _ := by rw [mul_pow (p * W)]; ring

/-- **P2 for the rescue law, exact cost**: every bank `d ≥ 5`. This is the form used by P6. -/
theorem rescue_transfer_exact (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d)
    (hodd : d%2=1) (hj : 2≤j) (hphys : 2*j≤d+1) (t : ℝ) (ht : 0≤t) (ht1 : t≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) (U : ℝ)
    (haux : (j.factorial : ℝ) *
      (generatingPolynomial (physicalWeight net.toPhysicalIncidence (rescueRefinedTime d j t))
        (physicalOutput net.toPhysicalIncidence) w).coeff j ≤
          ((3+rescueRefinedTime d j t)/18*∑ e, w e)^j*U) :
    (j.factorial : ℝ) *
      (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) w).coeff j ≤
      (rescuePathMarginal d t*∑ e, w e)^j*gateAwareCost d j t*U := by
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hphysR : 2*(j:ℝ)≤d+1 := by exact_mod_cast hphys
  have hq := repairSurvival_bounds d j hdR hjR
  have hg := repairGateMean_bounds d j hdR hjR
  have hc0 : 0≤rescueRefinedTrigger d j :=
    (by positivity : 0≤1/(d:ℝ)).trans (rescueRefinedTrigger_bounds d j hdR hjR).1
  have hα : 0≤rescueRefinedAlpha d j t := by
    unfold rescueRefinedAlpha
    nlinarith [mul_nonneg ht hc0]
  exact normalized_transfer _ _ _ _ _ _ _ _ _ U j (rescuePathMarginal_pos d t hdR ht)
    (gateBankFactor_nonneg d (repairSurvival d j) (t/d) j (by linarith) (by linarith)
      (div_nonneg ht (by linarith)) hphysR)
    (Real.sqrt_nonneg _) hα (rescue_refined_row_intensity d j t hdR hjR ht)
    (markedPath_gate_aware_comparison net emb d j hV hd hodd hj hphys t ht ht1 w hw) haux

/-- **P2 for the rescue law, with the R030 bank charge.** -/
theorem rescue_transfer (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 13≤d)
    (hodd : d%2=1) (hj : 2≤j) (hphys : 2*j≤d+1) (t : ℝ) (ht : 0≤t) (ht1 : t≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) (U : ℝ) (hU : 0≤U)
    (haux : (j.factorial : ℝ) *
      (generatingPolynomial (physicalWeight net.toPhysicalIncidence (rescueRefinedTime d j t))
        (physicalOutput net.toPhysicalIncidence) w).coeff j ≤
          ((3+rescueRefinedTime d j t)/18*∑ e, w e)^j*U) :
    (j.factorial : ℝ) *
      (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) w).coeff j ≤
      (rescuePathMarginal d t*∑ e, w e)^j*((1-bankLoss d j)^j)⁻¹*U := by
  have hdR : (13:ℝ)≤d := by exact_mod_cast hd
  have hphysR : 2*(j:ℝ)≤d+1 := by exact_mod_cast hphys
  refine (rescue_transfer_exact net emb d j hV (by omega) hodd hj hphys t ht ht1 w hw U haux).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (gateAwareCost_bound d j t hdR hj hphysR ht ht1) ?_) hU
  exact pow_nonneg (mul_nonneg (rescuePathMarginal_pos d t (by linarith) ht).le
    (Finset.sum_nonneg fun e _ => hw e)) j

/-- The redirection price is at most the rescue price at time zero. -/
theorem redirection_cost_le (d : ℝ) (j : ℕ) (h : ℝ) (hd : 5≤d) (hj : 2≤j) (h0 : 0≤h) (h1 : h≤1) :
    (Real.sqrt (repairSecondGate d j)*(repairComparatorMean d j h/R016.redirectionMarginal d h))^j ≤
      gateAwareCost d j 0 := by
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hq := repairSurvival_bounds d j hd hjR
  have hc0 : 0≤rescueRefinedTrigger d j :=
    (by positivity : 0≤1/d).trans (rescueRefinedTrigger_bounds d j hd hjR).1
  have hV : 0≤rescueRefinedVariance d j 0 := by unfold rescueRefinedVariance; positivity
  have hb0 : 0≤rescueRowMean d j (rescueRefinedTrigger d j) 0/rescuePathMarginal d 0 :=
    div_nonneg (rescueRowMean_pos d j _ 0 hd hjR hc0 le_rfl).le
      (rescuePathMarginal_pos d 0 hd le_rfl).le
  have hG : 0≤repairSecondGate d j := by unfold repairSecondGate; positivity
  unfold gateAwareCost
  rw [zero_div, gateBankFactor_zero, one_mul]
  have hsq := repair_cost_le_refined_zero d j h hd hj h0 h1
  unfold repairNormalizedCost rescueRefinedCost at hsq
  rw [rescueBankInflation_zero d (repairSurvival d j) j (by linarith), one_pow, one_mul] at hsq
  have hj0 : j≠0 := by omega
  refine pow_le_pow_left₀ ?_ ?_ j
  · refine mul_nonneg (Real.sqrt_nonneg _) (div_nonneg ?_ ?_)
    · unfold repairComparatorMean repairEta
      have : 0≤4*repairSurvival d j/(3+repairSurvival d j) :=
        div_nonneg (by linarith) (by linarith)
      have := mul_nonneg this h0
      linarith
    · have hm := R016.marginal_monotone d 0 h hd h0
      have : 0≤R016.redirectionMarginal d 0 := by
        unfold R016.redirectionMarginal
        have : 1/(24*d)≤1/6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith
  · have hlt := (pow_le_pow_iff_left₀ (mul_nonneg hG (sq_nonneg _))
      (mul_nonneg hV (sq_nonneg _)) hj0).1 hsq
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hb0)
    rw [mul_pow, mul_pow, Real.sq_sqrt hG, Real.sq_sqrt hV]
    exact hlt

/-- **P2 for the redirection law, exact cost.** -/
theorem redirection_transfer_exact (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d)
    (hodd : d%2=1) (hj : 2≤j) (hphys : 2*j≤d+1) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) (U : ℝ) (hU : 0≤U)
    (haux : (j.factorial : ℝ) *
      (generatingPolynomial (physicalWeight net.toPhysicalIncidence (h*repairEta d j))
        (physicalOutput net.toPhysicalIncidence) w).coeff j ≤
          ((3+repairEta d j*h)/18*∑ e, w e)^j*U) :
    (j.factorial : ℝ) *
      (generatingPolynomial (markedRedirectionWeight net emb h)
        (markedRedirectionPathOutput net emb) w).coeff j ≤
      (R016.redirectionMarginal d h*∑ e, w e)^j*gateAwareCost d j 0*U := by
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hp : 0<R016.redirectionMarginal d h := by
    have hm := R016.marginal_monotone d 0 h hdR h0
    have : 0<R016.redirectionMarginal d 0 := by
      unfold R016.redirectionMarginal
      have : 1/(24*(d:ℝ))≤1/120 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    linarith
  have hc := markedRedirection_coefficient_comparison net emb d j hV hd hodd hj hphys h h0 w hw
  have ht := normalized_transfer 1 (Real.sqrt (repairSecondGate d j)) 1
    (repairComparatorMean d j h) _ (R016.redirectionMarginal d h) (∑ e, w e) _ _ U j hp zero_le_one
    (Real.sqrt_nonneg _) zero_le_one (one_mul _) (by simpa using hc) haux
  refine ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (mul_nonneg hp.le (Finset.sum_nonneg fun e _ => hw e)) j)) hU)
  rw [one_mul]
  exact redirection_cost_le d j h hdR hj h0 h1

/-- **P2 for the redirection law, with the R030 bank charge.** -/
theorem redirection_transfer (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 13≤d)
    (hodd : d%2=1) (hj : 2≤j) (hphys : 2*j≤d+1) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) (U : ℝ) (hU : 0≤U)
    (haux : (j.factorial : ℝ) *
      (generatingPolynomial (physicalWeight net.toPhysicalIncidence (h*repairEta d j))
        (physicalOutput net.toPhysicalIncidence) w).coeff j ≤
          ((3+repairEta d j*h)/18*∑ e, w e)^j*U) :
    (j.factorial : ℝ) *
      (generatingPolynomial (markedRedirectionWeight net emb h)
        (markedRedirectionPathOutput net emb) w).coeff j ≤
      (R016.redirectionMarginal d h*∑ e, w e)^j*((1-bankLoss d j)^j)⁻¹*U := by
  have hdR : (13:ℝ)≤d := by exact_mod_cast hd
  have hphysR : 2*(j:ℝ)≤d+1 := by exact_mod_cast hphys
  refine (redirection_transfer_exact net emb d j hV (by omega) hodd hj hphys h h0 h1 w hw U hU
    haux).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (gateAwareCost_bound d j 0 hdR hj hphysR le_rfl zero_le_one) ?_) hU
  have hm := R016.marginal_monotone d 0 h (by linarith) h0
  have : 0≤R016.redirectionMarginal d 0 := by
    unfold R016.redirectionMarginal
    have : 1/(24*(d:ℝ))≤1/24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  exact pow_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun e _ => hw e)) j

end PoissonReserve.Paper1
