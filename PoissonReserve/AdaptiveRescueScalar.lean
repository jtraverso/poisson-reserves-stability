module

public import PoissonReserve.RescueScalarSpending
public import PoissonReserve.PhysicalCompression


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R020
open R019

/-- The full bank loss can be spent against any admissible base reserve. -/
theorem rescue_coarse_endpoint_spending_parametric (d g0 γ : ℝ) (j : ℕ)
    (hd : 5≤d) (hj : 2≤j) (hphys : 2*(j:ℝ)≤d+1)
    (hγ : 0≤γ) (horder : γ≤g0) (hdegree : (j:ℝ)*g0≤1)
    (hbudget : 2*rescueCoarseBudget d≤g0-γ) :
    rescueCoarseCost d j 1*degreeProfile g0 j^2≤degreeProfile γ j^2 := by
  have hjr : (2:ℝ)≤j := by exact_mod_cast hj
  have hcbar := rescueRefinedTrigger_bounds d j hd hjr
  have hc := rescueCoarseTrigger_lower d j hd hjr hphys
  have hd0 : 0<d := by linarith
  have hc0 : 0≤rescueCoarseTrigger d j :=
    (by positivity : (0:ℝ)≤1/d).trans (hcbar.1.trans hc)
  have hbpos := rescueRowMean_pos d j (rescueCoarseTrigger d j) 1 hd hjr hc0 (by norm_num)
  have hHpos : 0<rescueCoarseVariance d j (rescueCoarseTrigger d j) 1 := by
    unfold rescueCoarseVariance
    positivity
  have hIpos : 0<rescueCoarseIntensitySquare d j (rescueCoarseTrigger d j) 1 :=
    mul_pos hHpos (sq_pos_of_pos hbpos)
  have hloss := rescue_infinite_loss_bound d j hd hjr hphys
  have htransfer : 1-(j:ℝ)*(g0-γ)/2≤
      rescuePathMarginal d 1^2/rescueCoarseIntensitySquare d j (rescueCoarseTrigger d j) 1 := by
    have hm := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (α:=ℝ) j)
    nlinarith
  have hspend := profile_squared_scale_transfer g0 γ (rescuePathMarginal d 1^2)
    (rescueCoarseIntensitySquare d j (rescueCoarseTrigger d j) 1) j hj hγ horder hdegree hIpos htransfer
  have hnum : 1^2*(rescueCoarseVariance d j (rescueCoarseTrigger d j) 1*
      rescueRowMean d j (rescueCoarseTrigger d j) 1^2)^j*degreeProfile g0 j^2≤
      rescuePathMarginal d 1^(2*j)*degreeProfile γ j^2 := by
    simpa [rescueCoarseIntensitySquare,←pow_mul] using hspend
  have hn := normalized_power_spending _ _ _ _ _ _ j
    (rescuePathMarginal_pos d 1 hd (by norm_num)) hnum
  simpa [rescueCoarseCost] using hn

theorem rescue_coarse_path_spending_parametric (d g0 γ : ℝ) (j : ℕ) (t : ℝ)
    (hd : 5≤d) (hj : 2≤j) (hphys : 2*(j:ℝ)≤d+1)
    (ht : 0≤t) (ht1 : t≤1) (hγ : 0≤γ) (horder : γ≤g0)
    (hdegree : (j:ℝ)*g0≤1) (hbudget : 2*rescueCoarseBudget d≤g0-γ) :
    rescueCoarseCost d j t*degreeProfile g0 j^2≤degreeProfile γ j^2 := by
  exact (mul_le_mul_of_nonneg_right
    (rescue_coarse_cost_endpoint d j t hd hj ht ht1 hphys) (sq_nonneg _)).trans
      (rescue_coarse_endpoint_spending_parametric d g0 γ j hd hj hphys hγ horder hdegree hbudget)

def exactCurvatureReserve (s : ℝ) : ℝ := 11/(504*s)

theorem exactCurvatureReserve_nonneg (s : ℝ) (hs : 0≤s) : 0≤exactCurvatureReserve s := by
  unfold exactCurvatureReserve
  positivity

theorem exactCurvatureReserve_physical (s : ℝ) (j : ℕ)
    (hs : 0<s) (hj : (j:ℝ)≤2*s) : (j:ℝ)*exactCurvatureReserve s≤1 := by
  unfold exactCurvatureReserve
  rw [←mul_div_assoc]
  exact (div_le_one (by positivity : (0:ℝ)<504*s)).mpr (by nlinarith)

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

/-- The real grading parameter removes the 46s/48s rounding loss. -/
theorem physical_profile_exact_curvature (net : PhysicalIncidence E B R)
    (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (hs : 1≤Fintype.card B)
    (b : E→ℝ) (hb : ∀e,0≤b e) (j : ℕ) (hj : j≤2*Fintype.card B) :
    (generatingPolynomial (physicalWeight net t) (physicalOutput net) b).coeff j≤
      ((((3+t)/18)*(∑e,b e))^j/(j.factorial:ℝ))*
        degreeProfile (exactCurvatureReserve (Fintype.card B)) j := by
  have hsR : (1:ℝ)≤Fintype.card B := by exact_mod_cast hs
  have hs0 : (0:ℝ)<Fintype.card B := by linarith
  have hh := physical_profile_of_local net t ht ht1 (504*(Fintype.card B:ℝ)/11) (241/252)
    (by intro i k o z y v q hadm; exact R018.conditional_incidence_budget i k o z y v q t ht ht1 hadm)
    (by norm_num) (by nlinarith) (by nlinarith) b hb j hj
  have heq : 1/(504*(Fintype.card B:ℝ)/11)=exactCurvatureReserve (Fintype.card B) := by
    unfold exactCurvatureReserve
    field_simp
  rwa [heq] at hh

theorem physical_profile_exact_curvature_normalized (net : PhysicalIncidence E B R)
    (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (hs : 1≤Fintype.card B)
    (b : E→ℝ) (hb : ∀e,0≤b e) (j : ℕ) (hj : j≤2*Fintype.card B) :
    (j.factorial:ℝ)*(generatingPolynomial (physicalWeight net t) (physicalOutput net) b).coeff j≤
      ((((3+t)/18)*(∑e,b e))^j)*degreeProfile (exactCurvatureReserve (Fintype.card B)) j := by
  have hh := physical_profile_exact_curvature net t ht ht1 hs b hb j hj
  have hm := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤j.factorial by positivity)
  have hf : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  convert hm using 1
  field_simp

end PoissonReserve.R020
