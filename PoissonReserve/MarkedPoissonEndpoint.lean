module

public import PoissonReserve.MarkedRefinedGateMajorant
public import PoissonReserve.MarkedCoarseGateMajorant
public import PoissonReserve.RescueProfileFromMajorants
public import PoissonReserve.MarkedExactMarginal
public import PoissonReserve.PhysicalCardinality


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

theorem markedPath_profile_of_scalar_domain (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d j : ℕ) (hV : Fintype.card V=d+1)
    (hdom : RescuePhysicalScalarDomain (Fintype.card B) d j)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) b).coeff j ≤
      ((rescuePathMarginal d t * (∑ e,b e))^j/(j.factorial : ℝ)) *
        degreeProfile (1/(400*(Fintype.card B : ℝ))) j := by
  have hd := hdom.2.1
  have hodd := hdom.2.2.2.1
  have hj := hdom.2.2.2.2.1
  have hjs := hdom.2.2.2.2.2.1
  have hjd := hdom.2.2.2.2.2.2
  have hphys : 2*j ≤ d+1 := by omega
  apply rescue_profile_from_gate_majorants net.toPhysicalIncidence
    (markedPathWeight net emb d t) (markedPathOutput net emb)
    (markedPathWeight_probability net emb d t (by exact_mod_cast hd) ht ht1).1
    (markedPath_lawCompatible net emb d t) d j t b hb hdom ht ht1
  · intro _ S hS hSj
    exact markedInclusion_refined_gate_majorant net emb S hS d j hV hd hodd hj hphys hSj t ht ht1
  · intro _ S hS hSj
    exact markedInclusion_coarse_gate_majorant net emb S hS d j hV hd hodd hj hphys hSj.le t ht ht1

omit [Fintype E] in
theorem markedPath_marginal_nat (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d)
    (t : ℝ) (e : E) :
    marginalMass (markedPathWeight net emb d t) (markedPathOutput net emb) e = rescuePathMarginal d t := by
  have heq : (Fintype.card V : ℝ)-1 = d := by rw [hV]; push_cast; ring
  have hcast : 5 ≤ (Fintype.card V : ℝ)-1 := by rw [heq]; exact_mod_cast hd
  simpa only [heq] using markedPath_marginal_exact net emb t e hcast

omit [Fintype E] [Fintype V] [DecidableEq B] [Nonempty (BankState V)] in
theorem markedPath_output_rank (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (ω : MarkedRescueSample B R V) :
    (markedPathOutput net emb ω).card ≤ min (2*Fintype.card B) (Fintype.card R) := by
  have hcompat := markedRescue_compatible net emb ω.1.1 ω.1.2 ω.2
  exact Nat.le_min.mpr ⟨physical_compatible_card_le_columns net.toPhysicalIncidence _ hcompat,
    physical_compatible_card_le_rows net.toPhysicalIncidence _ hcompat⟩

omit [Fintype E] [Nonempty (BankState V)] in
theorem markedPath_coefficient_above_rank (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d t : ℝ) (b : E → ℝ) (j : ℕ)
    (hj : min (2*Fintype.card B) (Fintype.card R) < j) :
    (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) b).coeff j = 0 := by
  rw [generatingPolynomial_coeff]
  exact homogeneousMoment_above_rank _ _ _ _ (fun ω _ => markedPath_output_rank net emb ω) hj b

theorem markedPath_poisson_profile (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d : ℕ) (hV : Fintype.card V=d+1)
    (hd : 5≤d) (hodd : d%2=1) (hs : 1≤Fintype.card B)
    (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (b : E→ℝ) (hb : ∀ e,0≤b e)
    (j : ℕ) (hj : j≤min (2*Fintype.card B) (Fintype.card R)) :
    (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) b).coeff j ≤
      ((rescuePathMarginal d t*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(400*(Fintype.card B : ℝ))) j := by
  by_cases hj0 : j=0
  · subst j
    rw [generatingPolynomial_coeff_zero _ _ (markedPathWeight_probability net emb d t
      (by exact_mod_cast hd) ht ht1)]
    simp [degreeProfile_zero]
  by_cases hj1 : j=1
  · subst j
    rw [generatingPolynomial_coeff_one]
    simp_rw [markedPath_marginal_nat net emb d hV hd t]
    simp [degreeProfile_one,Finset.mul_sum]
  have hverts := embedded_vertex_count emb
  have hblocks := physical_block_vertex_count net emb
  have hdom : RescuePhysicalScalarDomain (Fintype.card B) d j := by
    unfold RescuePhysicalScalarDomain
    omega
  exact markedPath_profile_of_scalar_domain net emb d j hV hdom t ht ht1 b hb

/-- The same profile through every degree up to the column capacity; degrees
past the actual row capacity are identically zero. -/
theorem markedPath_all_degrees (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d : ℕ) (hV : Fintype.card V=d+1)
    (hd : 5≤d) (hodd : d%2=1) (hs : 1≤Fintype.card B)
    (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (b : E→ℝ) (hb : ∀ e,0≤b e)
    (j : ℕ) (hj : j≤2*Fintype.card B) :
    (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) b).coeff j ≤
      ((rescuePathMarginal d t*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(400*(Fintype.card B : ℝ))) j := by
  by_cases hr : j≤Fintype.card R
  · exact markedPath_poisson_profile net emb d hV hd hodd hs t ht ht1 b hb j (Nat.le_min.mpr ⟨hj,hr⟩)
  · rw [markedPath_coefficient_above_rank net emb d t b j (by omega)]
    have hdR : (5:ℝ)≤d := by exact_mod_cast hd
    have hsR : (1:ℝ)≤Fintype.card B := by exact_mod_cast hs
    have hs0 : (0:ℝ)<Fintype.card B := by linarith
    have hp : 0≤rescuePathMarginal d t := by
      have hbase := R016.endpoint_uniform_lower d hdR
      have hi : 0≤t/(36*(d:ℝ)) := by positivity
      unfold rescuePathMarginal
      linarith
    have hprof : 0≤degreeProfile (1/(400*(Fintype.card B : ℝ))) j := by
      apply degreeProfile_nonneg _ _ (by positivity)
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<400*(Fintype.card B : ℝ))).mpr
      have hjR : (j:ℝ)≤2*(Fintype.card B:ℝ) := by exact_mod_cast hj
      nlinarith
    exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hp (Finset.sum_nonneg (fun e _=>hb e))) j)
      (Nat.cast_nonneg (j.factorial))) hprof

end PoissonReserve.R019
