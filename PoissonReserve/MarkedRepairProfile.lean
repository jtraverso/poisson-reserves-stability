module

public import PoissonReserve.MarkedRepairComparison
public import PoissonReserve.RepairSelectedBaseProfile
public import PoissonReserve.CoefficientComparatorAlgebra


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

/-- The exact repair comparator is normalized without dividing by activities. -/
theorem repair_squared_comparison (d : ℝ) (j : ℕ) (h J J₀ W C : ℝ)
    (hd : 5≤d) (hh : 0≤h) (hJ : 0≤J)
    (hcomparison : J≤Real.sqrt (repairSecondGate d j)^j*J₀)
    (hbase : (j.factorial : ℝ)*J₀≤((((3+h*repairEta d j)/18)*W)^j)*C) :
    (J*(j.factorial : ℝ))^2≤(R016.redirectionMarginal d h*W)^(2*j)*
      (repairNormalizedCost d j h*C^2) := by
  have hV : 0≤repairSecondGate d j := by unfold repairSecondGate; positivity
  have hsq := gate_comparison_squared J J₀ 1 (repairSecondGate d j) 1
    ((3+h*repairEta d j)/18) ((3+h*repairEta d j)/18) W C j hJ
    (by norm_num) hV (by norm_num) (one_mul _) (by simpa using hcomparison) hbase
  have hm : (3+h*repairEta d j)/18=repairComparatorMean d j h := by
    unfold repairComparatorMean
    ring
  rw [hm,normalized_rescue_cost_identity _ _ _ (R016.redirectionMarginal d h) W C j
    (ne_of_gt (repairMarginal_pos d h hd hh))] at hsq
  simpa only [repairNormalizedCost,one_pow,one_mul,mul_assoc] using hsq

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]
  [Nonempty (BankState V)]

/-- The all-degree 1/(400s) Poisson profile for the actual marked continuation
R_h. Every bank, gate, curvature, and scalar comparison is instantiated. -/
theorem markedRedirection_poisson_profile
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d j : ℕ) (hV : Fintype.card V=d+1)
    (hdomain : RescuePhysicalScalarDomain (Fintype.card B) d j)
    (h : ℝ) (h0 : 0≤h) (h1 : h≤1) (b : E→ℝ) (hb : ∀e,0≤b e) :
    (generatingPolynomial (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) b).coeff j≤
      ((R016.redirectionMarginal d h*(∑e,b e))^j/(j.factorial : ℝ))*
        degreeProfile (1/(400*(Fintype.card B : ℝ))) j := by
  have hs := hdomain.1
  have hd := hdomain.2.1
  have hodd := hdomain.2.2.2.1
  have hj := hdomain.2.2.2.2.1
  have hjs := hdomain.2.2.2.2.2.1
  have hjd := hdomain.2.2.2.2.2.2
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hphys : 2*j≤d+1 := by omega
  have heta := repair_eta_bounds d j hdR hjR
  have htime : 0≤h*repairEta d j := mul_nonneg h0 heta.1
  have htime1 : h*repairEta d j≤1 := by
    calc
      _ ≤ 1*repairEta d j := mul_le_mul_of_nonneg_right h1 heta.1
      _ ≤ 1 := by simpa only [one_mul] using heta.2
  have hJ : 0≤(generatingPolynomial (markedRedirectionWeight net emb h)
      (markedRedirectionPathOutput net emb) b).coeff j := by
    rw [generatingPolynomial_coeff]
    exact homogeneousMoment_nonneg _ _ (markedRedirectionWeight_probability net emb h h0 h1).1 j b hb
  have hcomparison := markedRedirection_coefficient_comparison net emb d j hV hd hodd hj hphys h h0 b hb
  have hbase := repair_selected_base_profile net.toPhysicalIncidence d j hs hj hjs
    (h*repairEta d j) htime htime1 b hb
  apply repair_coefficient_profile_of_comparison (Fintype.card B) d j h _ (∑e,b e)
    hdomain h0 h1 (Finset.sum_nonneg (fun e _=>hb e))
  exact repair_squared_comparison d j h _ _ (∑e,b e) _ hdR h0 hJ hcomparison hbase

end PoissonReserve.R019
