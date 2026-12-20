module

public import PoissonReserve.MarkedCandidateMean
public import PoissonReserve.AuxiliaryBitAverages
public import PoissonReserve.RedirectionOptimization


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B R V : Type*} [Fintype B] [Fintype R] [Fintype V] [DecidableEq B]
  [DecidableEq R] [DecidableEq V] [Nonempty (BankState V)]

def candidateGateMean (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (c : R → Bool) (rate : ℝ) (p : B × Bool) : ℝ :=
  gateExpectation (fun g => candidateBankMean net emb (u,(g,c)) rate p)

def candidateBitsMean (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (rate : ℝ) (p : B × Bool) : ℝ :=
  categoryExpectation (fun c => candidateGateMean net emb u c rate p)

omit [Fintype R] in
theorem candidateGateMean_own (net : CompletePhysicalIncidence E B R) (emb : PhysicalVertexEmbedding B R V)
    (u : B → InjectionState) (c : R → Bool) (rate : ℝ) (p : B × Bool)
    (hc : c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2) :
    candidateGateMean net emb u c rate p = 1 - 1/(4*((Fintype.card V : ℝ)-1)) := by
  have heq : (fun g => candidateBankMean net emb (u,(g,c)) rate p) =
      (fun g => if g p.1 then (1 : ℝ) else 1 - 1/((Fintype.card V : ℝ)-1)) := by
    funext g
    exact candidateBankMean_own net emb (u,(g,c)) rate p hc
  rw [candidateGateMean, heq, gateExpectation_if]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

omit [Fintype R] in
theorem candidateGateMean_opposite_present (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (c : R → Bool)
    (rate : ℝ) (p q : B × Bool)
    (hq : canonicalRequestKey net u q = ((canonicalRequestKey net u p).1, !(canonicalRequestKey net u p).2))
    (hc : c (canonicalRequestKey net u p).1 = !(canonicalRequestKey net u p).2) :
    candidateGateMean net emb u c rate p = rate/(4*((Fintype.card V : ℝ)-1)) := by
  have heq : (fun g => candidateBankMean net emb (u,(g,c)) rate p) =
      (fun g => if g q.1 then (0 : ℝ) else rate/((Fintype.card V : ℝ)-1)) := by
    funext g
    exact candidateBankMean_opposite_present net emb (u,(g,c)) rate p q hq hc
  rw [candidateGateMean, heq, gateExpectation_if]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

omit [Fintype R] in
theorem candidateGateMean_opposite_absent (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (c : R → Bool)
    (rate : ℝ) (p : B × Bool)
    (hc : c (canonicalRequestKey net u p).1 = !(canonicalRequestKey net u p).2)
    (ho : markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) = false) :
    candidateGateMean net emb u c rate p =
      (if net.rowShared (canonicalRequestKey net u p).1 then 1 else rate) * (1 - 1/((Fintype.card V : ℝ)-1)) -
      (3*(if net.rowShared (canonicalRequestKey net u p).1 then 1 else rate) /
        (4*((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3))) *
        categoryIndicator (c (net.row (canonicalEdge net u p.1 (!p.2)))) (net.label (canonicalEdge net u p.1 (!p.2))) := by
  let K : ℝ := if net.rowShared (canonicalRequestKey net u p).1 then 1 else rate
  let C := categoryIndicator (c (net.row (canonicalEdge net u p.1 (!p.2)))) (net.label (canonicalEdge net u p.1 (!p.2)))
  let D : ℝ := ((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3)
  have heq : (fun g => candidateBankMean net emb (u,(g,c)) rate p) =
      (fun g => K*(1-1/((Fintype.card V : ℝ)-1)) + (-K*C/D)*gateBit (g p.1)) := by
    funext g
    rw [candidateBankMean_opposite_absent net emb (u,(g,c)) rate p hc ho]
    by_cases hcat : c (net.row (canonicalEdge net u p.1 (!p.2))) = net.label (canonicalEdge net u p.1 (!p.2))
    all_goals cases hg : g p.1 <;> simp [markedOccupied, hg, hcat, gateBit, categoryIndicator, K, C, D] <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> split_ifs <;> ring
  rw [candidateGateMean, heq, gateExpectation_affine]
  dsimp only [K,C,D]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem bool_opposite_of_ne (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem candidateBitsMean_present (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (rate : ℝ) (p q : B × Bool)
    (hq : canonicalRequestKey net u q = ((canonicalRequestKey net u p).1, !(canonicalRequestKey net u p).2)) :
    candidateBitsMean net emb u rate p = 1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
      rate/(8*((Fintype.card V : ℝ)-1)) := by
  have heq : (fun c => candidateGateMean net emb u c rate p) =
      (fun c => if c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2
        then 1 - 1/(4*((Fintype.card V : ℝ)-1)) else rate/(4*((Fintype.card V : ℝ)-1))) := by
    funext c
    by_cases hc : c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2
    · rw [ite_eq_left hc]
      exact candidateGateMean_own net emb u c rate p hc
    · rw [ite_eq_right hc]
      exact candidateGateMean_opposite_present net emb u c rate p q hq (bool_opposite_of_ne _ _ hc)
  rw [candidateBitsMean, heq, categoryExpectation_if]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem candidateBitsMean_absent (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (rate : ℝ) (p : B × Bool)
    (ho : markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) = false) :
    candidateBitsMean net emb u rate p = 1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
      (if net.rowShared (canonicalRequestKey net u p).1 then 1 else rate)/2 *
        R016.gainFactor ((Fintype.card V : ℝ)-1) := by
  let K : ℝ := if net.rowShared (canonicalRequestKey net u p).1 then 1 else rate
  have heq : (fun c => candidateGateMean net emb u c rate p) =
      (fun c => if c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2
        then 1 - 1/(4*((Fintype.card V : ℝ)-1))
        else K*(1 - 1/((Fintype.card V : ℝ)-1)) -
          (3*K/(4*((Fintype.card V : ℝ)-1)*((Fintype.card V : ℝ)-3))) *
          categoryIndicator (c (net.row (canonicalEdge net u p.1 (!p.2)))) (net.label (canonicalEdge net u p.1 (!p.2)))) := by
    funext c
    by_cases hc : c (canonicalRequestKey net u p).1 = (canonicalRequestKey net u p).2
    · rw [ite_eq_left hc]
      exact candidateGateMean_own net emb u c rate p hc
    · rw [ite_eq_right hc]
      exact candidateGateMean_opposite_absent net emb u c rate p (bool_opposite_of_ne _ _ hc) ho
  rw [candidateBitsMean, heq]
  change (categoryExpectation fun c => if c (net.row (canonicalEdge net u p.1 p.2)) = net.label (canonicalEdge net u p.1 p.2) then _ else _) = _
  rw [categoryExpectation_conditional _ _ (canonical_rows_distinct net u p)]
  dsimp only [K]
  unfold R016.gainFactor
  have hd : ((Fintype.card V : ℝ)-1)-2 = (Fintype.card V : ℝ)-3 := by ring
  rw [hd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem candidateBitsMean_formula (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (u : B → InjectionState) (rate : ℝ) (p : B × Bool) :
    candidateBitsMean net emb u rate p = 1/2 - 1/(8*((Fintype.card V : ℝ)-1)) +
      if markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2)
      then rate/(8*((Fintype.card V : ℝ)-1))
      else (if net.rowShared (canonicalRequestKey net u p).1 then 1 else rate)/2 *
        R016.gainFactor ((Fintype.card V : ℝ)-1) := by
  cases ho : markedRowAvailable net u (canonicalRequestKey net u p).1 (!(canonicalRequestKey net u p).2) with
  | false => simpa only [ho, Bool.false_eq_true, ite_false] using candidateBitsMean_absent net emb u rate p ho
  | true =>
      obtain ⟨q,hq⟩ := of_decide_eq_true ho
      simpa only [ho, ite_true] using candidateBitsMean_present net emb u rate p q hq

end PoissonReserve.R019
