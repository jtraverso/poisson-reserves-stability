module

public import PoissonReserve.Paper1.BridgeRayAssembly

/-!
# P6: the bridge obligations above the ray, for one accepted size

For a size `s` accepted by `sizeOk` with bank table `dR`, every bank `d ≥ dR[j-2]` satisfies the
rescue and redirection obligations of `BridgeAssembly` (`ray_rescue`, `ray_redirection`).
`dminOdd s j` is the smallest admissible bank; when `dR[j-2] ≤ dminOdd s j` every admissible bank
is above the ray (`le_of_dminOdd`).
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1.RayCert
open PoissonReserve.Paper1 R019 R020

theorem ray_rescue (s : ℕ) (hs : 0 < s) (cert : List (List (List ℕ))) (pwW pwO dR : List ℕ)
    (hok : sizeOk Prices.linesOne s cert pwW pwO dR = true)
    {E B R : Type*} [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (hB : Fintype.card B = s) (d j : ℕ)
    (hj2 : 2 ≤ j) (hjs : j ≤ 2 * s) (hd : dR.getD (j - 2) 0 ≤ d) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ∃ U : ℝ, AuxiliaryBound net.toPhysicalIncidence (rescueRefinedTime d j t) j U ∧
      gateAwareCost d j t * U ≤ degreeProfile ((1147 / 12500 : ℝ) / Fintype.card B) j := by
  have h13 : 13 ≤ dR.getD (j - 2) 0 := (ray_aux Prices.linesOne (fun L h => h) s hs cert pwW pwO dR
    hok j hj2 hjs net.toPhysicalIncidence hB 0 le_rfl zero_le_one).1
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast (show 5 ≤ d by omega)
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  obtain ⟨⟨hu0, hu1⟩, -, hη⟩ := auxiliary_times d j t hdR hJ ht0 ht1
  obtain ⟨h13, hph, hpos, haux⟩ := ray_aux Prices.linesOne (fun L h => h) s hs cert pwW pwO dR hok
    j hj2 hjs net.toPhysicalIncidence hB _ hu0 (hu1.trans hη)
  rw [hB]
  exact ⟨_, haux, ray_cost s hs j hj2 hjs _ d h13 hph hpos hd t ht0 ht1⟩

theorem ray_redirection (s : ℕ) (hs : 0 < s) (cert : List (List (List ℕ))) (pwW pwO dR : List ℕ)
    (hok : sizeOk Prices.linesOne s cert pwW pwO dR = true)
    {E B R : Type*} [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : CompletePhysicalIncidence E B R) (hB : Fintype.card B = s) (d j : ℕ)
    (hj2 : 2 ≤ j) (hjs : j ≤ 2 * s) (hd : dR.getD (j - 2) 0 ≤ d) (h : ℝ) (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    ∃ U : ℝ, 0 ≤ U ∧ AuxiliaryBound net.toPhysicalIncidence (h * repairEta d j) j U ∧
      gateAwareCost d j 0 * U ≤ degreeProfile ((1147 / 12500 : ℝ) / Fintype.card B) j := by
  have h13 : 13 ≤ dR.getD (j - 2) 0 := (ray_aux Prices.linesOne (fun L h => h) s hs cert pwW pwO dR
    hok j hj2 hjs net.toPhysicalIncidence hB 0 le_rfl zero_le_one).1
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast (show 5 ≤ d by omega)
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  obtain ⟨-, ⟨hu0, hu1⟩, hη⟩ := auxiliary_times d j h hdR hJ h0 h1
  obtain ⟨h13, hph, hpos, haux⟩ := ray_aux Prices.linesOne (fun L h => h) s hs cert pwW pwO dR hok
    j hj2 hjs net.toPhysicalIncidence hB _ hu0 (hu1.trans hη)
  have hD := degreeProfile_gam_nonneg s j hs hjs
  rw [hB]
  exact ⟨_, mul_nonneg (pow_pos hpos j).le hD, haux,
    ray_cost s hs j hj2 hjs _ d h13 hph hpos hd 0 le_rfl zero_le_one⟩

/-- The smallest odd bank allowed by the bridge's range at size `s` and degree `j`. -/
def dminOdd (s j : ℕ) : ℕ :=
  let m := max 13 (max ((7 * s - 1) / 2) (j + 2 * s - 1))
  if m % 2 = 0 then m + 1 else m

theorem le_of_dminOdd (s j d : ℕ) (hd13 : 13 ≤ d) (hodd : d % 2 = 1) (h7 : 7 * s ≤ 2 * d + 2)
    (hj : j + 2 * s ≤ d + 1) : dminOdd s j ≤ d := by
  unfold dminOdd
  simp only
  split_ifs with h <;> omega

end PoissonReserve.Paper1.RayCert
