module

public import PoissonReserve.ConditionalPatterns
public import Mathlib.Tactic.GCongr

/-!
Bounds for every real time in [0,1], not a rational time grid.
The formulas are the conditional OO/OI/II factors of R016, A.3--A.4.
-/

@[expose] public section


noncomputable section

namespace PoissonReserve.R018

def conditionalOO (i : PinType) (h : ℝ) : ℝ :=
  match i.val with | 0 => 1/2 | 1 => 1 - 2/(2+h)^2 | _ => 0

def conditionalOI (i : PinType) (h : ℝ) : ℝ :=
  match i.val with
  | 0 => h/(2*(3+h))
  | 1 => h/(6*(1+h/2)*(1+2*h/3))
  | 2 => h/(2+h)
  | _ => 0

def conditionalII (i : PinType) (h : ℝ) : ℝ :=
  match i.val with
  | 0 => h^2/(3+h)^2
  | 1 => h^2/(3+2*h)^2
  | 2 => h^2/(2+h)^2
  | _ => 0

theorem oo_B_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ 1-2/(2+h)^2 ∧ 1-2/(2+h)^2 ≤ 7/9 := by
  have hd : 0 < (2+h)^2 := by positivity
  have hs : h^2 ≤ h := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hupper : 2/(2+h)^2 ≤ 1 := (div_le_iff₀ hd).2 (by nlinarith)
  have hlower : (2/9 : ℝ) ≤ 2/(2+h)^2 :=
    (le_div_iff₀ hd).2 (by nlinarith)
  constructor <;> linarith

theorem oi_A_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ h/(2*(3+h)) ∧ h/(2*(3+h)) ≤ 1/8 := by
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 2*(3+h))).2
    nlinarith

theorem oi_B_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ h/(6*(1+h/2)*(1+2*h/3)) ∧
      h/(6*(1+h/2)*(1+2*h/3)) ≤ 1/15 := by
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 6*(1+h/2)*(1+2*h/3))).2
    have hp : 0 ≤ (1-h)*(3-h) := mul_nonneg (by linarith) (by linarith)
    nlinarith

theorem oi_C_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ h/(2+h) ∧ h/(2+h) ≤ 1/3 := by
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 2+h)).2
    nlinarith

theorem ii_A_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ h^2/(3+h)^2 ∧ h^2/(3+h)^2 ≤ 1/16 := by
  have hs : h^2 ≤ h := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < (3+h)^2)).2
    nlinarith

theorem ii_B_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ h^2/(3+2*h)^2 ∧ h^2/(3+2*h)^2 ≤ 1/25 := by
  have hs : h^2 ≤ h := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < (3+2*h)^2)).2
    nlinarith

theorem ii_C_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ h^2/(2+h)^2 ∧ h^2/(2+h)^2 ≤ 1/9 := by
  have hs : h^2 ≤ h := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < (2+h)^2)).2
    nlinarith

theorem conditionalOO_bounds (i : PinType) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ conditionalOO i h ∧ conditionalOO i h ≤ (endpointOO i : ℝ) := by
  fin_cases i <;> norm_num [conditionalOO, endpointOO]
  obtain ⟨ha, hb⟩ := oo_B_bounds h h0 h1
  constructor <;> linarith

theorem conditionalOI_bounds (i : PinType) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ conditionalOI i h ∧ conditionalOI i h ≤ (endpointOI i : ℝ) := by
  fin_cases i <;> norm_num [conditionalOI, endpointOI]
  · exact oi_A_bounds h h0 h1
  · exact oi_B_bounds h h0 h1
  · exact oi_C_bounds h h0 h1

theorem conditionalII_bounds (i : PinType) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ conditionalII i h ∧ conditionalII i h ≤ (endpointII i : ℝ) := by
  fin_cases i <;> norm_num [conditionalII, endpointII]
  · exact ii_A_bounds h h0 h1
  · exact ii_B_bounds h h0 h1
  · exact ii_C_bounds h h0 h1

def conditionalIncidenceBudget (i j : PinType) (o z y v q : ℕ) (h : ℝ) : ℝ :=
  o * conditionalOO i h +
  (z-q) * conditionalOI i h / (optimizedWeight i : ℝ) +
  q * (conditionalOI i h + conditionalOI j h + conditionalOI i h * conditionalOI j h) *
    (optimizedWeight j : ℝ) / (optimizedWeight i : ℝ) +
  (y-q) * conditionalOI j h * (optimizedWeight j : ℝ) / (optimizedWeight i : ℝ) +
  v * conditionalII j h / (optimizedWeight i : ℝ)

theorem conditional_incidence_le_endpoint (i j : PinType) (o z y v q : ℕ)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hqz : q ≤ z) (hqy : q ≤ y) :
    conditionalIncidenceBudget i j o z y v q h ≤
      (endpointIncidenceBudget i j o z y v q : ℝ) := by
  have hO := conditionalOO_bounds i h h0 h1
  have hC := conditionalOI_bounds i h h0 h1
  have hCj := conditionalOI_bounds j h h0 h1
  have hDj := conditionalII_bounds j h h0 h1
  have hwi : 0 < (optimizedWeight i : ℝ) := by
    exact_mod_cast (optimized_weight_bounds i).1
  have hwj : 0 ≤ (optimizedWeight j : ℝ) := by
    exact_mod_cast le_of_lt (optimized_weight_bounds j).1
  have hzq : (0 : ℝ) ≤ (z : ℝ) - q := by
    apply sub_nonneg.mpr
    exact_mod_cast hqz
  have hyq : (0 : ℝ) ≤ (y : ℝ) - q := by
    apply sub_nonneg.mpr
    exact_mod_cast hqy
  unfold conditionalIncidenceBudget endpointIncidenceBudget
  push_cast
  gcongr <;> linarith [hC.1, hC.2, hCj.1, hCj.2, hO.2, hDj.2]

theorem conditional_incidence_budget (i j : PinType) (o z y v q : ℕ)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hp : IncidenceAdmissible i j o z y v q) :
    conditionalIncidenceBudget i j o z y v q h ≤ 241/252 := by
  have hq := endpoint_incidence_budget i j o z y v q hp
  rcases hp with ⟨_, _, _, _, hqz, hqy⟩
  apply le_trans (conditional_incidence_le_endpoint i j o z y v q h h0 h1 hqz hqy)
  have hc : (endpointIncidenceBudget i j o z y v q : ℝ) ≤ ((241/252 : ℚ) : ℝ) := by
    exact_mod_cast hq
  norm_num at hc
  exact hc

end PoissonReserve.R018
