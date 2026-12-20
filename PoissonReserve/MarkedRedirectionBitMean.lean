module

public import PoissonReserve.MarkedRedirectionCandidate
public import PoissonReserve.MarkedCandidateBitMean


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype B] [Fintype R] [Fintype V] [DecidableEq B]
  [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

def redirectionCandidateGateMean (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (c : R → Bool) (rate : ℝ) (p : B × Bool) : ℝ :=
  gateExpectation (fun g => redirectionCandidateBankMean net emb (u,(g,c)) rate p)

def redirectionCandidateBitsMean (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (rate : ℝ) (p : B × Bool) : ℝ :=
  categoryExpectation (fun c => redirectionCandidateGateMean net emb u c rate p)

omit [Fintype R] in
theorem redirectionCandidateGateMean_own (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (c : R → Bool) (rate : ℝ) (p : B × Bool)
    (hc : c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2) :
    redirectionCandidateGateMean net emb u c rate p = 1 - 1/(4*((Fintype.card V : ℝ)-1)) := by
  have heq : (fun g => redirectionCandidateBankMean net emb (u,(g,c)) rate p) =
      (fun g => if g p.1 then (1 : ℝ) else 1 - 1/((Fintype.card V : ℝ)-1)) := by
    funext g
    exact redirectionCandidateBankMean_own net emb (u,(g,c)) rate p hc
  rw [redirectionCandidateGateMean, heq, gateExpectation_if]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

omit [Fintype R] in
theorem redirectionCandidateGateMean_opposite_absent (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (c : R → Bool)
    (rate : ℝ) (p : B × Bool)
    (hc : c (canonicalRequestKey net u p).1 = !(canonicalRequestKey net u p).2)
    (ho : markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) = false) :
    redirectionCandidateGateMean net emb u c rate p =
      rate * (1 - 1/((Fintype.card V : ℝ)-1)) -
      (3*rate /
        (4*((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3))) *
        categoryIndicator (c (net.row (canonicalEdge net u p.1 (!p.2)))) (net.label (canonicalEdge net u p.1 (!p.2))) := by
  let K : ℝ := rate
  let C := categoryIndicator (c (net.row (canonicalEdge net u p.1 (!p.2)))) (net.label (canonicalEdge net u p.1 (!p.2)))
  let D : ℝ := ((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3)
  have heq : (fun g => redirectionCandidateBankMean net emb (u,(g,c)) rate p) =
      (fun g => K*(1-1/((Fintype.card V : ℝ)-1)) + (-K*C/D)*gateBit (g p.1)) := by
    funext g
    rw [redirectionCandidateBankMean_opposite_absent net emb (u,(g,c)) rate p hc ho]
    by_cases hcat : c (net.row (canonicalEdge net u p.1 (!p.2))) = net.label (canonicalEdge net u p.1 (!p.2))
    all_goals cases hg : g p.1 <;> simp [markedOccupied, hg, hcat, gateBit, categoryIndicator, K, C, D] <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring
  rw [redirectionCandidateGateMean, heq, gateExpectation_affine]
  dsimp only [K,C,D]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem redirectionCandidateBitsMean_absent (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (rate : ℝ) (p : B × Bool)
    (ho : markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) = false) :
    redirectionCandidateBitsMean net emb u rate p = 1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
      rate/2 *
        R016.gainFactor ((Fintype.card V : ℝ)-1) := by
  let K : ℝ := rate
  have heq : (fun c => redirectionCandidateGateMean net emb u c rate p) =
      (fun c => if c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2
        then 1 - 1/(4*((Fintype.card V : ℝ)-1))
        else K*(1 - 1/((Fintype.card V : ℝ)-1)) -
          (3*K/(4*((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3))) *
          categoryIndicator (c (net.row (canonicalEdge net u p.1 (!p.2)))) (net.label (canonicalEdge net u p.1 (!p.2)))) := by
    funext c
    by_cases hc : c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2
    · rw [ite_eq_left hc]
      exact redirectionCandidateGateMean_own net emb u c rate p hc
    · rw [ite_eq_right hc]
      exact redirectionCandidateGateMean_opposite_absent net emb u c rate p (bool_opposite_of_ne _ _ hc) ho
  rw [redirectionCandidateBitsMean, heq]
  change (categoryExpectation fun c => if c (net.row (canonicalEdge net u p.1 p.2)) = net.label (canonicalEdge net u p.1 p.2) then _ else _) = _
  rw [categoryExpectation_conditional _ _ (canonical_rows_distinct net u p)]
  dsimp only [K]
  unfold R016.gainFactor
  have hd : ((Fintype.card V : ℝ)-1)-2 = (Fintype.card V : ℝ)-3 := by ring
  rw [hd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

omit [Fintype R] [Nonempty (BankState V)] in
theorem redirectionCandidateGateMean_opposite_present (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (c : R → Bool)
    (rate : ℝ) (p : B × Bool)
    (hc : c (canonicalRequestKey net u p).1 = !(canonicalRequestKey net u p).2)
    (ho : markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) = true) :
    redirectionCandidateGateMean net emb u c rate p = 0 := by
  have heq : (fun g => redirectionCandidateBankMean net emb (u,(g,c)) rate p) = (fun _ => 0) := by
    funext g
    exact redirectionCandidateBankMean_opposite_present net emb (u,(g,c)) rate p hc ho
  rw [redirectionCandidateGateMean,heq,gateExpectation_const]

theorem redirectionCandidateBitsMean_present (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (rate : ℝ) (p : B × Bool)
    (ho : markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) = true) :
    redirectionCandidateBitsMean net emb u rate p = 1/2 - 1/(8*((Fintype.card V : ℝ)-1)) := by
  have heq : (fun c => redirectionCandidateGateMean net emb u c rate p) =
      (fun c => if c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2
        then 1 - 1/(4*((Fintype.card V : ℝ)-1)) else 0) := by
    funext c
    by_cases hc : c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2
    · rw [ite_eq_left hc]
      exact redirectionCandidateGateMean_own net emb u c rate p hc
    · rw [ite_eq_right hc]
      exact redirectionCandidateGateMean_opposite_present net emb u c rate p (bool_opposite_of_ne _ _ hc) ho
  rw [redirectionCandidateBitsMean,heq,categoryExpectation_if]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem redirectionCandidateBitsMean_formula (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (rate : ℝ) (p : B × Bool) :
    redirectionCandidateBitsMean net emb u rate p = 1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
      if markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2)
      then 0 else rate/2 * R016.gainFactor ((Fintype.card V : ℝ)-1) := by
  cases ho : markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) with
  | false => simpa only [ho,Bool.false_eq_true,ite_false] using redirectionCandidateBitsMean_absent net emb u rate p ho
  | true => simpa only [ho,ite_true,add_zero] using redirectionCandidateBitsMean_present net emb u rate p ho

end PoissonReserve.R019
