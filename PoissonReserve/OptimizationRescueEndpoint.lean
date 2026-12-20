module

public import PoissonReserve.OptimizationRescueComparison
public import PoissonReserve.MarkedPoissonEndpoint


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R020
open R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

theorem markedPath_profile_91_of_scalar_domain (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d j : ℕ) (hV : Fintype.card V=d+1)
    (hdom : RescuePhysicalScalarDomain (Fintype.card B) d j)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) b).coeff j ≤
      ((rescuePathMarginal d t * (∑ e,b e))^j/(j.factorial : ℝ)) *
        degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
  have hd := hdom.2.1
  have hodd := hdom.2.2.2.1
  have hj := hdom.2.2.2.2.1
  have hjs := hdom.2.2.2.2.2.1
  have hjd := hdom.2.2.2.2.2.2
  have hphys : 2*j ≤ d+1 := by omega
  apply rescue_optimized_profile_from_gate_majorants net.toPhysicalIncidence
    (markedPathWeight net emb d t) (markedPathOutput net emb)
    (markedPathWeight_probability net emb d t (by exact_mod_cast hd) ht ht1).1
    (markedPath_lawCompatible net emb d t) d j t b hb hdom ht ht1
  · intro _ S hS hSj
    exact markedInclusion_refined_gate_majorant net emb S hS d j hV hd hodd hj hphys hSj t ht ht1
  · intro _ S hS hSj
    exact markedInclusion_coarse_gate_majorant net emb S hS d j hV hd hodd hj hphys hSj.le t ht ht1

theorem markedPath_poisson_profile_91 (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d : ℕ) (hV : Fintype.card V=d+1)
    (hd : 5≤d) (hodd : d%2=1) (hs : 1≤Fintype.card B)
    (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (b : E→ℝ) (hb : ∀ e,0≤b e)
    (j : ℕ) (hj : j≤min (2*Fintype.card B) (Fintype.card R)) :
    (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) b).coeff j ≤
      ((rescuePathMarginal d t*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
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
  exact markedPath_profile_91_of_scalar_domain net emb d j hV hdom t ht ht1 b hb

/-- The same profile through every degree up to the column capacity; degrees
past the actual row capacity are identically zero. -/
theorem markedPath_all_degrees_91 (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (d : ℕ) (hV : Fintype.card V=d+1)
    (hd : 5≤d) (hodd : d%2=1) (hs : 1≤Fintype.card B)
    (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (b : E→ℝ) (hb : ∀ e,0≤b e)
    (j : ℕ) (hj : j≤2*Fintype.card B) :
    (generatingPolynomial (markedPathWeight net emb d t) (markedPathOutput net emb) b).coeff j ≤
      ((rescuePathMarginal d t*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
  by_cases hr : j≤Fintype.card R
  · exact markedPath_poisson_profile_91 net emb d hV hd hodd hs t ht ht1 b hb j (Nat.le_min.mpr ⟨hj,hr⟩)
  · rw [markedPath_coefficient_above_rank net emb d t b j (by omega)]
    have hdR : (5:ℝ)≤d := by exact_mod_cast hd
    have hsR : (1:ℝ)≤Fintype.card B := by exact_mod_cast hs
    have hs0 : (0:ℝ)<Fintype.card B := by linarith
    have hp : 0≤rescuePathMarginal d t := by
      have hbase := R016.endpoint_uniform_lower d hdR
      have hi : 0≤t/(36*(d:ℝ)) := by positivity
      unfold rescuePathMarginal
      linarith
    have hprof : 0≤degreeProfile (1/(91*(Fintype.card B : ℝ))) j := by
      apply degreeProfile_nonneg _ _ (by positivity)
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<91*(Fintype.card B : ℝ))).mpr
      have hjR : (j:ℝ)≤2*(Fintype.card B:ℝ) := by exact_mod_cast hj
      nlinarith
    exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hp (Finset.sum_nonneg (fun e _=>hb e))) j)
      (Nat.cast_nonneg (j.factorial))) hprof


end PoissonReserve.R020
