module

public import PoissonReserve.PhysicalRefinedCategories
public import PoissonReserve.RequirementMajorantMonotonicity
public import PoissonReserve.MarkedInclusionBankPolynomial
public import PoissonReserve.RescueParameterBounds


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]
  [Nonempty (BankState V)]

theorem markedInclusion_refined_gate_majorant_n
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (n j : ℕ) (hV : Fintype.card V=2*n) (hn : 3≤n)
    (hj : 2≤j) (hjn : j≤n) (hSj : S.card=j) (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    markedInclusion net emb (2*(n : ℝ)-1) t S ≤
      rescueBankInflation (2*(n : ℝ)-1) (repairSurvival (2*(n : ℝ)-1) j) t j *
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
        (repairSurvival (2*(n : ℝ)-1) j) (repairHazard (2*(n : ℝ)-1) j)
        (t*rescueRefinedTrigger (2*(n : ℝ)-1) j) (rescuePrivateClock (2*(n : ℝ)-1) t) := by
  have hnR : (3:ℝ)≤n := by exact_mod_cast hn
  have hdR : 5≤2*(n : ℝ)-1 := by linarith
  have hd0 : 0<2*(n : ℝ)-1 := by linarith
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hq := repairSurvival_bounds (2*(n : ℝ)-1) j hdR hjR
  have hq0 : 0<repairSurvival (2*(n : ℝ)-1) j := by linarith
  have hr := (rescuePrivateClock_bounds (2*(n : ℝ)-1) t hdR ht ht1).1
  have hphys : 2*(S.card : ℝ)≤(2*(n : ℝ)-1)+1 := by
    rw [hSj]
    have hh : (j : ℝ)≤n := by exact_mod_cast hjn
    linarith
  have hb := markedInclusion_bank_polynomial_bound net emb S hS n j hV hn hj hjn hSj.le t ht ht1
  have ha := physical_requirement_refined_average net S hS (2*(n : ℝ)-1)
    (repairSurvival (2*(n : ℝ)-1) j) t (rescuePrivateClock (2*(n : ℝ)-1) t)
    hd0 hq0 hq.2 ht hr hphys
  unfold physicalRequirementBankAverage at ha
  have hbase : markedInclusion net emb (2*(n : ℝ)-1) t S ≤
      rescueBankInflation (2*(n : ℝ)-1) (repairSurvival (2*(n : ℝ)-1) j) t S.card *
        physicalRequirementMajorantAverage net S (repairSurvival (2*(n : ℝ)-1) j)
          (t/(2*(n : ℝ)-1)) (rescuePrivateClock (2*(n : ℝ)-1) t) := by
    apply hb.trans
    convert ha using 1
    apply Finset.sum_congr rfl
    intro θ _
    by_cases hu : ∀ e ∈ S,physicalCanonical net θ.1 e <;> simp [hu]
  have htr : t/(2*(n : ℝ)-1)≤t*rescueRefinedTrigger (2*(n : ℝ)-1) j := by
    simpa only [one_div,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left
      (rescueRefinedTrigger_bounds (2*(n : ℝ)-1) j hdR hjR).1 ht
  have hm := physicalRequirementMajorantAverage_mono net S (repairSurvival (2*(n : ℝ)-1) j)
    (t/(2*(n : ℝ)-1)) (t*rescueRefinedTrigger (2*(n : ℝ)-1) j)
    (rescuePrivateClock (2*(n : ℝ)-1) t) hq0.le (div_nonneg ht hd0.le) hr htr
  have hK := rescueBankInflation_nonneg (2*(n : ℝ)-1)
    (repairSurvival (2*(n : ℝ)-1) j) t S.card hd0 hq0.le ht hphys
  have hfin := hbase.trans (mul_le_mul_of_nonneg_left hm hK)
  rw [physical_requirement_auxiliary_average net S hS] at hfin
  have heq : 1-repairSurvival (2*(n : ℝ)-1) j=repairHazard (2*(n : ℝ)-1) j := by
    unfold repairSurvival
    ring
  simpa only [hSj,heq] using hfin

theorem markedInclusion_refined_gate_majorant
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d) (hodd : d%2=1)
    (hj : 2≤j) (hphys : 2*j≤d+1) (hSj : S.card=j)
    (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    markedInclusion net emb d t S ≤
      rescueBankInflation d (repairSurvival d j) t j *
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
        (repairSurvival d j) (repairHazard d j)
        (t*rescueRefinedTrigger d j) (rescuePrivateClock d t) := by
  let n := (d+1)/2
  have hn : 3≤n := by dsimp [n]; omega
  have hnV : Fintype.card V=2*n := by dsimp [n]; omega
  have hjn : j≤n := by dsimp [n]; omega
  have heqN : 2*n=d+1 := by dsimp [n]; omega
  have heq : 2*(n : ℝ)-1=d := by
    have hh : 2*(n : ℝ)=(d : ℝ)+1 := by exact_mod_cast heqN
    linarith
  simpa only [heq] using markedInclusion_refined_gate_majorant_n net emb S hS n j hnV hn hj hjn hSj t ht ht1

end PoissonReserve.R019
