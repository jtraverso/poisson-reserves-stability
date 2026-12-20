module

public import PoissonReserve.RedirectionOptimizedEndpoint
public import PoissonReserve.OptimizationRescueScalar
public import PoissonReserve.MarkedRepairAllDegrees
public import PoissonReserve.BankParityCompletion


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R020
open R019

theorem redirection_optimized_coefficient_profile_of_comparison (s d j : ℕ) (t J W : ℝ)
    (h : RescuePhysicalScalarDomain s d j) (ht : 0 ≤ t) (hW : 0 ≤ W)
    (hcomparison : (J * (j.factorial : ℝ)) ^ 2 ≤
      (R016.redirectionMarginal d t * W) ^ (2 * j) * rescueSelectedCost s d j 0) :
    J ≤ ((R016.redirectionMarginal d t * W) ^ j / (j.factorial : ℝ)) *
      degreeProfile (1 / (91 * (s : ℝ))) j := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by have := h.1; omega)
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast h.2.1
  have hjs : (j : ℝ) ≤ 2 * s := by exact_mod_cast h.2.2.2.2.2.1
  have hp := repairMarginal_pos d t hd ht
  have hC : 0 ≤ degreeProfile (1 / (91 * (s : ℝ))) j := by
    apply degreeProfile_nonneg _ _ (by positivity)
    rw [mul_one_div]
    apply (div_le_one (by positivity)).mpr
    nlinarith
  have hspend := rescue_optimized_all_scalar_spending s d j 0 h (by norm_num) (by norm_num)
  have hsq := hcomparison.trans
    (mul_le_mul_of_nonneg_left hspend (pow_nonneg (mul_nonneg hp.le hW) (2 * j)))
  have hr : 0 ≤ (R016.redirectionMarginal d t * W) ^ j * degreeProfile (1 / (91 * (s : ℝ))) j := by
    exact mul_nonneg (pow_nonneg (mul_nonneg hp.le hW) j) hC
  have hsq' : (J * (j.factorial : ℝ)) ^ 2 ≤
      ((R016.redirectionMarginal d t * W) ^ j * degreeProfile (1 / (91 * (s : ℝ))) j) ^ 2 := by
    simpa [mul_pow, ← pow_mul, Nat.mul_comm] using hsq
  have hlin : J * (j.factorial : ℝ) ≤
      (R016.redirectionMarginal d t * W) ^ j * degreeProfile (1 / (91 * (s : ℝ))) j := by nlinarith
  have hfact : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hdiv := (le_div_iff₀ hfact).mpr hlin
  convert hdiv using 1
  ring

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]
  [Nonempty (BankState V)]

/-- Every redirection time inherits the optimized zero-rescue scalar profile.
The auxiliary inclusion polynomial is evaluated at its actual earlier time. -/
theorem markedRedirection_optimized_global_profile
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d j : ℕ) (hV : Fintype.card V=d+1)
    (hdom : RescuePhysicalScalarDomain (Fintype.card B) d j)
    (h : ℝ) (h0 : 0≤h) (h1 : h≤1) (b : E→ℝ) (hb : ∀e,0≤b e) :
    (generatingPolynomial (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) b).coeff j≤
      ((R016.redirectionMarginal d h*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
  have hs := hdom.1
  have hd := hdom.2.1
  have hodd := hdom.2.2.2.1
  have hj := hdom.2.2.2.2.1
  have hjs := hdom.2.2.2.2.2.1
  have hjd := hdom.2.2.2.2.2.2
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hphys : 2*j≤d+1 := by omega
  have heta := repair_eta_bounds d j hdR hjR
  have htime : 0≤h*repairEta d j := mul_nonneg h0 heta.1
  have htime_le : h*repairEta d j≤repairEta d j := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 heta.1
  have htime1 : h*repairEta d j≤1 := htime_le.trans heta.2
  have hJ : 0≤(generatingPolynomial (markedRedirectionWeight net emb h)
      (markedRedirectionPathOutput net emb) b).coeff j := by
    rw [generatingPolynomial_coeff]
    exact homogeneousMoment_nonneg _ _ (markedRedirectionWeight_probability net emb h h0 h1).1 j b hb
  have hcomparison := markedRedirection_coefficient_comparison net emb d j hV hd hodd hj hphys h h0 b hb
  have hp := repairMarginal_pos d h hdR h0
  have hsum : 0≤∑e,b e := Finset.sum_nonneg (fun e _=>hb e)
  have hpower : 0≤(R016.redirectionMarginal d h*(∑e,b e))^(2*j) :=
    pow_nonneg (mul_nonneg hp.le hsum) (2*j)
  apply redirection_optimized_coefficient_profile_of_comparison
    (Fintype.card B) d j h _ (∑e,b e) hdom h0 hsum
  by_cases hfinite : RescueFiniteDomain (Fintype.card B) d j
  · have hupper : h*repairEta d j≤(rescueRatTime d j : ℝ) := by
      rw [←repairEta_eq_rat_time]
      exact htime_le
    have hbase := rescue_finite_selected_profile net.toPhysicalIncidence d j
      (h*repairEta d j) hfinite htime hupper b hb
    have hsq := repair_squared_comparison d j h _ _ (∑e,b e) _
      hdR h0 hJ hcomparison hbase
    have hcost := mul_le_mul_of_nonneg_right (repair_cost_le_refined_zero d j h hdR hj h0 h1)
      (sq_nonneg (rescueFiniteCoefficient (Fintype.card B) d j : ℝ))
    have hh := hsq.trans (mul_le_mul_of_nonneg_left hcost hpower)
    simpa only [rescueSelectedCost,ite_eq_left hfinite] using hh
  · have hbase := physical_profile_48 net.toPhysicalIncidence
      (h*repairEta d j) htime htime1 hs b hb j hjs
    have hsq := repair_squared_comparison d j h _ _ (∑e,b e) _
      hdR h0 hJ hcomparison hbase
    have hcost := mul_le_mul_of_nonneg_right (repair_cost_le_coarse_zero d j h hdR hj h0 h1)
      (sq_nonneg (degreeProfile (1/(48*(Fintype.card B : ℝ))) j))
    have hh := hsq.trans (mul_le_mul_of_nonneg_left hcost hpower)
    simpa only [rescueSelectedCost,ite_eq_right hfinite] using hh

/-- Global reserve 1/(91s), with degrees zero and one and the killed range included. -/
theorem markedRedirection_one_ninety_first_all_degrees
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d) (hodd : d%2=1)
    (hs : 1≤Fintype.card B) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (b : E→ℝ) (hb : ∀e,0≤b e) (j : ℕ) (hj : j≤2*Fintype.card B) :
    (generatingPolynomial (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) b).coeff j≤
      ((R016.redirectionMarginal d h*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
  by_cases hj0 : j=0
  · subst j
    simpa only [degreeProfile_zero] using
      markedRedirection_all_degrees net emb d hV hd hodd hs h h0 h1 b hb 0 (by omega)
  · by_cases hj1 : j=1
    · subst j
      simpa only [degreeProfile_one] using
        markedRedirection_all_degrees net emb d hV hd hodd hs h h0 h1 b hb 1 (by omega)
    · have hj2 : 2≤j := by omega
      by_cases hroom : j+2*Fintype.card B≤d+1
      · have hgeom := physical_block_vertex_count net emb
        exact markedRedirection_optimized_global_profile net emb d j hV
          ⟨hs,hd,(by omega),hodd,hj2,hj,hroom⟩ h h0 h1 b hb
      · rw [markedRedirection_coefficient_above_rank net emb d j hV (by omega) h b]
        have hsR : (0:ℝ)<Fintype.card B := by exact_mod_cast (show 0<Fintype.card B by omega)
        have hjR : (j:ℝ)≤2*(Fintype.card B : ℝ) := by exact_mod_cast hj
        have hprof : 0≤degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
          apply degreeProfile_nonneg _ _ (by positivity)
          rw [mul_one_div]
          exact (div_le_one (by positivity)).mpr (by nlinarith)
        have hp := repairMarginal_pos d h (by exact_mod_cast hd) h0
        have hsum : 0≤∑e,b e := Finset.sum_nonneg (fun e _=>hb e)
        exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hp.le hsum) j) (Nat.cast_nonneg _)) hprof

omit [Nonempty (BankState V)] in
/-- The improved global theorem needs no additional bank-state existence assumption. -/
theorem markedRedirection_one_ninety_first_constructed_bank
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d) (hodd : d%2=1)
    (hs : 1≤Fintype.card B) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (b : E→ℝ) (hb : ∀e,0≤b e) (j : ℕ) (hj : j≤2*Fintype.card B) :
    (generatingPolynomial (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) b).coeff j≤
      ((R016.redirectionMarginal d h*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
  have : Nonempty (BankState V) := bankState_nonempty_of_odd_parameter d hV hodd
  exact markedRedirection_one_ninety_first_all_degrees net emb d hV hd hodd hs h h0 h1 b hb j hj

end PoissonReserve.R020
