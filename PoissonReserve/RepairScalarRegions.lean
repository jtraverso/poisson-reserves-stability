module

public import PoissonReserve.RepairScalarDefinitions
public import PoissonReserve.RescueAllScalar


@[expose] public section

noncomputable section
namespace PoissonReserve.R019

def repairBaseProfile (s d : ℕ) : ℝ :=
  if s = 1 then 1/4 else if s = 2 ∧ d = 7 then 1/48 else 1/(48*(s : ℝ))

theorem repair_ratio_general (s d j : ℝ) (hs : 4 ≤ s)
    (hd : (7*s-2)/2 ≤ d) (hj : 2 ≤ j) :
    1 - 11*j/(1200*s) ≤ R016.endpointMarginal d ^ 2 / repairIntensitySquare d j 1 := by
  have hc := repair_transfer_polynomial_general (s-4) (d-(7*s-2)/2) (j-2)
    (by linarith) (by linarith) (by linarith)
  have hid : 0 ≤ repairTransferDifference d j 11 (1200*s) := by
    convert hc using 1
    congr 1 <;> ring
  exact repair_transfer_quotient_bound d j 11 (1200*s) (by linarith) hj (by positivity) hid

theorem repair_ratio_s3 (d j : ℝ) (hd : 11 ≤ d) (hj : 2 ≤ j) :
    1 - 11*j/3600 ≤ R016.endpointMarginal d ^ 2 / repairIntensitySquare d j 1 := by
  have hc := repair_transfer_polynomial_s3 (d-11) (j-2) (by linarith) (by linarith)
  have hid : 0 ≤ repairTransferDifference d j 11 3600 := by
    convert hc using 1
    congr 1 <;> ring
  exact repair_transfer_quotient_bound d j 11 3600 (by linarith) hj (by norm_num) hid

theorem repair_ratio_s2_large (d j : ℝ) (hd : 9 ≤ d) (hj : 2 ≤ j) :
    1 - 11*j/2400 ≤ R016.endpointMarginal d ^ 2 / repairIntensitySquare d j 1 := by
  have hc := repair_transfer_polynomial_s2_large (d-9) (j-2) (by linarith) (by linarith)
  have hid : 0 ≤ repairTransferDifference d j 11 2400 := by
    convert hc using 1
    congr 1 <;> ring
  exact repair_transfer_quotient_bound d j 11 2400 (by linarith) hj (by norm_num) hid

theorem repair_ratio_s2_small (d j : ℝ) (hd : 7 ≤ d) (hj : 2 ≤ j) :
    1 - 47*j/4800 ≤ R016.endpointMarginal d ^ 2 / repairIntensitySquare d j 1 := by
  have hc := repair_transfer_polynomial_s2_small (d-7) (j-2) (by linarith) (by linarith)
  have hid : 0 ≤ repairTransferDifference d j 47 4800 := by
    convert hc using 1
    congr 1 <;> ring
  exact repair_transfer_quotient_bound d j 47 4800 (by linarith) hj (by norm_num) hid

theorem repair_ratio_s1 (d : ℝ) (hd : 5 ≤ d) :
    100/133 ≤ R016.endpointMarginal d ^ 2 / repairIntensitySquare d 2 1 := by
  have hc := repair_transfer_polynomial_s1 (d-5) (by linarith)
  have hid : 0 ≤ repairTransferDifference d 2 (33/2) 133 := by
    convert hc using 1
    congr 1
    ring
  have h := repair_transfer_quotient_bound d 2 (33/2) 133 hd (by norm_num) (by norm_num) hid
  norm_num at h ⊢
  exact h

theorem repair_ratio_physical (s d j : ℕ) (h : RescuePhysicalScalarDomain s d j)
    (hs2 : 2 ≤ s) :
    1 - (j : ℝ) * (repairBaseProfile s d - 1/(400*(s : ℝ))) / 2 ≤
      R016.endpointMarginal d ^ 2 / repairIntensitySquare d j 1 := by
  obtain ⟨hs, hd5, hphys, hodd, hj, hjs, hjd⟩ := h
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  by_cases hs4 : 4 ≤ s
  · have h := repair_ratio_general s d j (by exact_mod_cast hs4) (by
        have hh : (7 : ℝ)*s ≤ 2*d+2 := by exact_mod_cast hphys
        linarith) hjr
    have hneq1 : s ≠ 1 := by omega
    have hneq2 : s ≠ 2 := by omega
    unfold repairBaseProfile
    simp only [hneq1, hneq2, false_and, ite_false]
    have hid := R016.profile400_general_threshold (s : ℝ) (by exact_mod_cast (show s ≠ 0 by omega))
    convert h using 1
    calc
      1 - (j : ℝ) * (1 / (48 * s) - 1 / (400 * s)) / 2 =
          1 - (j : ℝ) * ((1 / (48 * s) - 1 / (400 * s)) / 2) := by ring
      _ = _ := by rw [hid]; ring
  · have hsCases : s = 2 ∨ s = 3 := by omega
    rcases hsCases with rfl | rfl
    · by_cases hd7 : d = 7
      · subst d
        have hh := repair_ratio_s2_small 7 j (by norm_num) hjr
        norm_num [repairBaseProfile] at hh ⊢
        convert hh using 1; ring
      · have hd9 : (9 : ℝ) ≤ d := by exact_mod_cast (show 9 ≤ d by omega)
        have hh := repair_ratio_s2_large d j hd9 hjr
        norm_num [repairBaseProfile, hd7] at hh ⊢
        convert hh using 1; ring
    · have hd11 : (11 : ℝ) ≤ d := by exact_mod_cast (show 11 ≤ d by omega)
      have hh := repair_ratio_s3 d j hd11 hjr
      norm_num [repairBaseProfile] at hh ⊢
      convert hh using 1; ring

end PoissonReserve.R019
