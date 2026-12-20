module

public import PoissonReserve.MarkedRepairProfile
public import PoissonReserve.MarkedRedirectionMarginal
public import PoissonReserve.PhysicalCardinality


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]

omit [Fintype E] in
/-- The actual marked continuation has no coefficient above the physical
row/column rank. The statement needs no positivity assumption on activities. -/
theorem markedRedirection_coefficient_above_rank
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d j : ℕ) (hV : Fintype.card V=d+1)
    (hj : min (2*Fintype.card B) (d+1-2*Fintype.card B)<j)
    (h : ℝ) (b : E→ℝ) :
    (generatingPolynomial (markedRedirectionWeight net emb h)
      (markedRedirectionPathOutput net emb) b).coeff j=0 := by
  rw [generatingPolynomial_coeff]
  apply homogeneousMoment_above_rank _ _ (min (2*Fintype.card B) (d+1-2*Fintype.card B)) j _ hj b
  intro ω _
  have hc := markedRedirection_compatible net emb ω.1.1 ω.1.2 ω.2
  have hcol := physical_compatible_card_le_columns net.toPhysicalIncidence
    (markedRedirectionPathOutput net emb ω) hc
  have hroom := physical_compatible_vertex_room net emb (markedRedirectionPathOutput net emb ω) hc
  exact le_min hcol (by omega)

variable [Nonempty (BankState V)]

/-- The complete R_h coefficient profile, including degrees zero and one.
The stated range 0≤j≤2s includes any degrees already killed by vertex room. -/
theorem markedRedirection_all_degrees
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d) (hodd : d%2=1)
    (hs : 1≤Fintype.card B) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (b : E→ℝ) (hb : ∀e,0≤b e) (j : ℕ) (hj : j≤2*Fintype.card B) :
    (generatingPolynomial (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) b).coeff j≤
      ((R016.redirectionMarginal d h*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(400*(Fintype.card B : ℝ))) j := by
  by_cases hj0 : j=0
  · subst j
    rw [generatingPolynomial_coeff_zero _ _ (markedRedirectionWeight_probability net emb h h0 h1)]
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,degreeProfile_zero,mul_one,le_refl]
  · by_cases hj1 : j=1
    · subst j
      rw [generatingPolynomial_coeff_one]
      simp_rw [markedRedirection_marginal_exact]
      have hbank : (Fintype.card V : ℝ)-1=(d : ℝ) := by
        have hh : (Fintype.card V : ℝ)=(d : ℝ)+1 := by exact_mod_cast hV
        linarith
      rw [hbank,←Finset.mul_sum]
      simp only [pow_one,Nat.factorial_one,Nat.cast_one,div_one,degreeProfile_one,mul_one,le_refl]
    · have hj2 : 2≤j := by omega
      by_cases hroom : j+2*Fintype.card B≤d+1
      · have hgeom := physical_block_vertex_count net emb
        apply markedRedirection_poisson_profile net emb d j hV _ h h0 h1 b hb
        exact ⟨hs,hd,(by omega),hodd,hj2,hj,hroom⟩
      · rw [markedRedirection_coefficient_above_rank net emb d j hV (by omega) h b]
        have hsR : (0:ℝ)<Fintype.card B := by exact_mod_cast (show 0<Fintype.card B by omega)
        have hjR : (j:ℝ)≤2*(Fintype.card B : ℝ) := by exact_mod_cast hj
        have hprof : 0≤degreeProfile (1/(400*(Fintype.card B : ℝ))) j := by
          apply degreeProfile_nonneg _ _ (by positivity)
          rw [mul_one_div]
          apply (div_le_one (by positivity)).mpr
          nlinarith
        have hp := repairMarginal_pos d h (by exact_mod_cast hd) h0
        have hsum : 0≤∑e,b e := Finset.sum_nonneg (fun e _=>hb e)
        exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hp.le hsum) j) (Nat.cast_nonneg _)) hprof

end PoissonReserve.R019
