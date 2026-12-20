module

public import PoissonReserve.MarkedInclusionBankPolynomial
public import PoissonReserve.PhysicalCategoryProducts
public import PoissonReserve.RequirementCoarseBound


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R] [DecidableEq V]
  [Nonempty (BankState V)]

/-- The complete coarse comparison for the actual marked sampler, after
integrating its bank, categories, gates, and injections. -/
theorem markedInclusion_coarse_gate_majorant_n
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (n j : ℕ) (hV : Fintype.card V=2*n) (hn : 3≤n)
    (hj : 2≤j) (hjn : j≤n) (hSj : S.card≤j) (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    markedInclusion net emb (2*(n : ℝ)-1) t S≤
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
        (repairSurvival (2*(n : ℝ)-1) j) (repairHazard (2*(n : ℝ)-1) j)
        (t*rescueCoarseTrigger (2*(n : ℝ)-1) j) (rescuePrivateClock (2*(n : ℝ)-1) t) := by
  classical
  have hnR : (3:ℝ)≤n := by exact_mod_cast hn
  have hdR : 5≤2*(n : ℝ)-1 := by linarith
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hq := repairSurvival_bounds (2*(n : ℝ)-1) j hdR hjR
  have hr := (rescuePrivateClock_bounds (2*(n : ℝ)-1) t hdR ht ht1).1
  have hcast : ((2*n-1 : ℕ) : ℝ)=2*(n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have hbank := markedInclusion_bank_polynomial_bound net emb S hS n j hV hn hj hjn hSj t ht ht1
  have hmajorant : markedInclusion net emb (2*(n : ℝ)-1) t S≤
      physicalRequirementMajorantAverage net S (repairSurvival (2*(n : ℝ)-1) j)
        (t*rescueCoarseTrigger (2*(n : ℝ)-1) j) (rescuePrivateClock (2*(n : ℝ)-1) t) := by
    apply hbank.trans
    unfold physicalRequirementMajorantAverage
    apply Finset.sum_le_sum
    intro θ _
    apply mul_le_mul_of_nonneg_left _ (markedAuxiliaryWeight_probability.1 θ)
    split_ifs
    · have hh := requirementBankPolynomial_coarse_bound (physicalRescueRequirement net θ) S
        (2*n-1) j (by omega) (by omega) (by omega) hSj
        (repairSurvival (2*(n : ℝ)-1) j) t (rescuePrivateClock (2*(n : ℝ)-1) t)
        (by linarith) ht hr
      simpa only [hcast] using hh
    · exact le_rfl
  rw [physical_requirement_auxiliary_average net S hS] at hmajorant
  have ha : 1-repairSurvival (2*(n : ℝ)-1) j=repairHazard (2*(n : ℝ)-1) j := by
    unfold repairSurvival
    ring
  simpa only [ha] using hmajorant

/-- The coarse gate majorant in the natural odd-bank parameter used by the
final all-degree theorem. No comparison hypothesis is assumed. -/
theorem markedInclusion_coarse_gate_majorant
    (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (d j : ℕ) (hV : Fintype.card V=d+1) (hd : 5≤d) (hodd : d%2=1)
    (hj : 2≤j) (hphys : 2*j≤d+1) (hSj : S.card≤j)
    (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    markedInclusion net emb d t S≤
      rescueGateAverage (restrictIncidence net.toPhysicalIncidence S hS)
        (repairSurvival d j) (repairHazard d j)
        (t*rescueCoarseTrigger d j) (rescuePrivateClock d t) := by
  let n := (d+1)/2
  have hn : 3≤n := by dsimp [n]; omega
  have hnV : Fintype.card V=2*n := by dsimp [n]; omega
  have hjn : j≤n := by dsimp [n]; omega
  have heqN : 2*n=d+1 := by dsimp [n]; omega
  have heq : 2*(n : ℝ)-1=d := by
    have hh : 2*(n : ℝ)=(d : ℝ)+1 := by exact_mod_cast heqN
    linarith
  simpa only [heq] using markedInclusion_coarse_gate_majorant_n net emb S hS n j hnV hn hj hjn hSj t ht ht1

end PoissonReserve.R019
