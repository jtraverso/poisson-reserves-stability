module

public import PoissonReserve.RedirectionRequirementBank
public import PoissonReserve.RepairCategoryAverages
public import PoissonReserve.RescueProfileFromMajorants


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]
  [Nonempty (BankState V)]

/-- Concrete bank integration and exact category averaging give the R_h gate
majorant for every compatible inclusion. -/
theorem markedRedirectionInclusion_gate_majorant_n
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (n j : ℕ) (hV : Fintype.card V=2*n) (hn : 3≤n)
    (hj : 2≤j) (hjn : j≤n) (hSj : S.card≤j) (h : ℝ) (h0 : 0≤h) :
    markedRedirectionInclusion net emb h S≤
      repairGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
        (repairSurvival (2*(n : ℝ)-1) j) (repairHazard (2*(n : ℝ)-1) j) h := by
  have hh := markedRedirectionInclusion_bank_bound net emb S hS n j hV hn hj hjn hSj h h0
  change markedRedirectionInclusion net emb h S≤
    physicalRepairMajorantAverage net S (repairSurvival (2*(n : ℝ)-1) j) h at hh
  rw [physical_repair_auxiliary_average net S hS] at hh
  have ha : 1-repairSurvival (2*(n : ℝ)-1) j=repairHazard (2*(n : ℝ)-1) j := by
    unfold repairSurvival
    ring
  simpa only [ha] using hh

theorem markedRedirectionInclusion_gate_majorant
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d) (hodd : d%2=1)
    (hj : 2≤j) (hphys : 2*j≤d+1) (hSj : S.card≤j) (h : ℝ) (h0 : 0≤h) :
    markedRedirectionInclusion net emb h S≤
      repairGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
        (repairSurvival d j) (repairHazard d j) h := by
  let n := (d+1)/2
  have hn : 3≤n := by dsimp [n]; omega
  have hnV : Fintype.card V=2*n := by dsimp [n]; omega
  have hjn : j≤n := by dsimp [n]; omega
  have heqN : 2*n=d+1 := by dsimp [n]; omega
  have heq : 2*(n : ℝ)-1=d := by
    have hh : 2*(n : ℝ)=(d : ℝ)+1 := by exact_mod_cast heqN
    linarith
  simpa only [heq] using
    markedRedirectionInclusion_gate_majorant_n net emb S hS n j hnV hn hj hjn hSj h h0

/-- Coefficient comparison from the actual marked R_h law to its concrete
unmarked comparison law, with the exact second-moment multiplier. -/
theorem markedRedirection_coefficient_comparison
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d) (hodd : d%2=1)
    (hj : 2≤j) (hphys : 2*j≤d+1) (h : ℝ) (h0 : 0≤h)
    (b : E→ℝ) (hb : ∀e,0≤b e) :
    (generatingPolynomial (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb) b).coeff j≤
      Real.sqrt (repairSecondGate d j)^j *
        (generatingPolynomial (physicalWeight net.toPhysicalIncidence (h*repairEta d j))
          (physicalOutput net.toPhysicalIncidence) b).coeff j := by
  apply generatingCoefficient_compare_on_compatible (physicalCompatible net.toPhysicalIncidence)
    (markedRedirectionWeight net emb h) (markedRedirectionPathOutput net emb)
    (physicalWeight net.toPhysicalIncidence (h*repairEta d j)) (physicalOutput net.toPhysicalIncidence)
    (markedRedirection_lawCompatible net emb h) (physical_lawCompatible net.toPhysicalIncidence _) b hb j
  intro S hS hcard
  have hg := repair_gate_path (restrictIncidence net.toPhysicalIncidence S hS) d j h
    (by exact_mod_cast hd) (by exact_mod_cast hj) h0
  have hg' : repairGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
      (repairSurvival d j) (repairHazard d j) h≤
      Real.sqrt (repairSecondGate d j)^j *
        inclusionMass (physicalWeight net.toPhysicalIncidence (h*repairEta d j))
          (physicalOutput net.toPhysicalIncidence) S := by
    simpa only [Fintype.card_coe,hcard,physicalInclusion_restrict_univ] using hg
  exact (markedRedirectionInclusion_gate_majorant net emb S hS d j hV hd hodd hj hphys
    (le_of_eq hcard) h h0).trans hg'

end PoissonReserve.R019
