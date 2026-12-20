module

public import PoissonReserve.RedirectionFactorization
public import PoissonReserve.OptimizedCurvature


@[expose] public section

noncomputable section

open scoped BigOperators

namespace PoissonReserve.R019

open PoissonReserve.R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

def blockInclusionFactor (net : RedirectionIncidence E B) (h : ℝ) (A : Finset E) (b : B) : ℝ :=
  blockFactor (outgoingEdges net.source A b).card (incomingEdges net.requester A b).card h

def globalConditionalRatio (net : RedirectionIncidence E B) (h : ℝ)
    (A : Finset E) (e f : E) : ℝ :=
  redirectionInclusion net h (insert e (insert f A)) * redirectionInclusion net h A /
    (redirectionInclusion net h (insert e A) * redirectionInclusion net h (insert f A))

def blockConditionalRatio (net : RedirectionIncidence E B) (h : ℝ)
    (A : Finset E) (e f : E) (b : B) : ℝ :=
  blockInclusionFactor net h (insert e (insert f A)) b * blockInclusionFactor net h A b /
    (blockInclusionFactor net h (insert e A) b * blockInclusionFactor net h (insert f A) b)

theorem globalConditionalRatio_symmetric (net : RedirectionIncidence E B) (h : ℝ)
    (A : Finset E) (e f : E) :
    globalConditionalRatio net h A e f = globalConditionalRatio net h A f e := by
  simp only [globalConditionalRatio, Finset.insert_comm]
  ring

omit [Fintype B] in
theorem blockInclusionFactor_positive (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (A : Finset E) (b : B) : 0 < blockInclusionFactor net h A b := by
  unfold blockInclusionFactor
  have hk := (blockAssignments_compatible net A b).1
  rw [blockAssignments_card] at hk
  exact blockFactor_positive _ _ h hk h0

theorem globalConditionalRatio_factorization (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) :
    globalConditionalRatio net h A e f = ∏ b, blockConditionalRatio net h A e f b := by
  have henew : e ∉ insert f A := by simp [he, hef]
  have pa : inclusionPrefactor net h A ≠ 0 := ne_of_gt (inclusionPrefactor_positive net h h0 A)
  have pe : (1/2 : ℝ)*privateMultiplier net h e ≠ 0 := by
    have hp := inclusionPrefactor_positive net h h0 {e}
    simpa [inclusionPrefactor] using ne_of_gt hp
  have pf : (1/2 : ℝ)*privateMultiplier net h f ≠ 0 := by
    have hp := inclusionPrefactor_positive net h h0 {f}
    simpa [inclusionPrefactor] using ne_of_gt hp
  have pe' : privateMultiplier net h e ≠ 0 := (mul_ne_zero_iff.mp pe).2
  have pf' : privateMultiplier net h f ≠ 0 := (mul_ne_zero_iff.mp pf).2
  have epos : (∏ b, blockInclusionFactor net h (insert e A) b) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun b _ => blockInclusionFactor_positive net h h0 _ b))
  have fpos : (∏ b, blockInclusionFactor net h (insert f A) b) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun b _ => blockInclusionFactor_positive net h h0 _ b))
  have hfact (S : Finset E) : redirectionInclusion net h S =
      inclusionPrefactor net h S * ∏ b, blockInclusionFactor net h S b :=
    redirectionInclusion_factorization net h S
  simp only [globalConditionalRatio, hfact, blockConditionalRatio,
    Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [inclusionPrefactor_insert net h _ e henew,
    inclusionPrefactor_insert net h A f hf, inclusionPrefactor_insert net h A e he]
  field_simp

omit [Fintype E] [Fintype B] in
theorem outgoing_insert_count (net : RedirectionIncidence E B) (A : Finset E)
    (e : E) (he : e ∉ A) (b : B) :
    (outgoingEdges net.source (insert e A) b).card =
      (outgoingEdges net.source A b).card + if net.source e = b then 1 else 0 := by
  by_cases hs : net.source e = b
  · simp [outgoingEdges, Finset.filter_insert, hs, he, Nat.add_comm]
  · simp [outgoingEdges, Finset.filter_insert, hs]

omit [Fintype E] [Fintype B] in
theorem incoming_insert_count (net : RedirectionIncidence E B) (A : Finset E)
    (e : E) (he : e ∉ A) (b : B) :
    (incomingEdges net.requester (insert e A) b).card =
      (incomingEdges net.requester A b).card + if net.requester e = some b then 1 else 0 := by
  by_cases hs : net.requester e = some b
  · simp [incomingEdges, Finset.filter_insert, hs, he, Nat.add_comm]
  · simp [incomingEdges, Finset.filter_insert, hs]

omit [Fintype E] [Fintype B] in
theorem blockConditionalRatio_symmetric (net : RedirectionIncidence E B) (h : ℝ)
    (A : Finset E) (e f : E) (b : B) :
    blockConditionalRatio net h A e f b = blockConditionalRatio net h A f e b := by
  simp only [blockConditionalRatio, Finset.insert_comm]
  ring

omit [Fintype E] [Fintype B] in
theorem blockInclusionFactor_insert_inactive (net : RedirectionIncidence E B) (h : ℝ)
    (A : Finset E) (e : E) (he : e ∉ A) (b : B)
    (hs : net.source e ≠ b) (ht : net.requester e ≠ some b) :
    blockInclusionFactor net h (insert e A) b = blockInclusionFactor net h A b := by
  simp only [blockInclusionFactor, outgoing_insert_count net A e he b,
    incoming_insert_count net A e he b, hs, ht, ite_false, Nat.add_zero]

omit [Fintype B] in
theorem blockConditionalRatio_inactive (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (A : Finset E) (e f : E) (he : e ∉ A) (hef : e ≠ f) (b : B)
    (hs : net.source e ≠ b) (ht : net.requester e ≠ some b) :
    blockConditionalRatio net h A e f b = 1 := by
  have he' : e ∉ insert f A := by simp [he, hef]
  unfold blockConditionalRatio
  rw [blockInclusionFactor_insert_inactive net h _ e he' b hs ht,
    blockInclusionFactor_insert_inactive net h A e he b hs ht]
  have hA := ne_of_gt (blockInclusionFactor_positive net h h0 A b)
  have hfA := ne_of_gt (blockInclusionFactor_positive net h h0 (insert f A) b)
  field_simp

omit [Fintype B] in
theorem local_pair_capacities (net : RedirectionIncidence E B) (A : Finset E)
    (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) (b : B) :
    let k := (outgoingEdges net.source A b).card
    let l := (incomingEdges net.requester A b).card
    k + (if net.source e = b then 1 else 0) + (if net.source f = b then 1 else 0) ≤ 2 ∧
    k+l+(if net.source e = b then 1 else 0)+(if net.source f = b then 1 else 0)+
      (if net.requester e = some b then 1 else 0)+(if net.requester f = some b then 1 else 0) ≤ 3 := by
  dsimp only
  have he' : e ∉ insert f A := by simp [he, hef]
  have hc := blockAssignments_compatible net (insert e (insert f A)) b
  have hk := hc.1
  have hkl := hc.2.1
  rw [blockAssignments_card] at hk
  rw [blockAssignments_card, blockIncomingRows_card] at hkl
  simp only [outgoing_insert_count net _ e he' b, incoming_insert_count net _ e he' b,
    outgoing_insert_count net A f hf b, incoming_insert_count net A f hf b] at hk hkl
  constructor <;> omega

omit [Fintype B] in
theorem blockConditionalRatio_OO (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (b : B) (hes : net.source e = b) (hfs : net.source f = b) :
    blockConditionalRatio net h A e f b =
      1+conditionalOO (blockPinType net.source net.requester A b) h := by
  have het : net.requester e ≠ some b := by simpa [hes] using net.noLoop e
  have hft : net.requester f ≠ some b := by simpa [hfs] using net.noLoop f
  have he' : e ∉ insert f A := by simp [he, hef]
  have hc := local_pair_capacities net A e f he hf hef b
  simp only [hes, hfs, het, hft, ite_true, ite_false, Nat.add_zero] at hc
  have hp := pinTypeOf_counts (outgoingEdges net.source A b).card
    (incomingEdges net.requester A b).card (by omega)
  have ht := block_ratio_OO_of_type (blockPinType net.source net.requester A b) h h0
    (by simpa [blockPinType, hp.1, hp.2, Nat.add_assoc] using hc.1)
    (by simpa [blockPinType, hp.1, hp.2, Nat.add_assoc] using hc.2)
  simp only [blockPinType, hp.1, hp.2] at ht
  simp only [blockPinType]
  rw [← ht]
  simp only [blockConditionalRatio, blockInclusionFactor, blockRatioOO,
    outgoing_insert_count net _ e he' b, incoming_insert_count net _ e he' b,
    outgoing_insert_count net A e he b, incoming_insert_count net A e he b,
    outgoing_insert_count net A f hf b, incoming_insert_count net A f hf b,
    hes, hfs, het, hft, ite_true, ite_false, Nat.add_zero, Nat.add_assoc]
  ring

omit [Fintype B] in
theorem blockConditionalRatio_OI (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (b : B) (hes : net.source e = b) (hft : net.requester f = some b) :
    blockConditionalRatio net h A e f b =
      1+conditionalOI (blockPinType net.source net.requester A b) h := by
  have het : net.requester e ≠ some b := by simpa [hes] using net.noLoop e
  have hfs : net.source f ≠ b := by intro hf'; exact net.noLoop f (by simpa [hf'] using hft)
  have he' : e ∉ insert f A := by simp [he, hef]
  have hc := local_pair_capacities net A e f he hf hef b
  simp only [hes, hfs, het, hft, ite_true, ite_false, Nat.add_zero] at hc
  have hp := pinTypeOf_counts (outgoingEdges net.source A b).card
    (incomingEdges net.requester A b).card (by omega)
  have ht := block_ratio_OI_of_type (blockPinType net.source net.requester A b) h h0
    (by simpa [blockPinType, hp.1, hp.2] using hc.1)
    (by simpa [blockPinType, hp.1, hp.2, Nat.add_assoc] using hc.2)
  simp only [blockPinType, hp.1, hp.2] at ht
  simp only [blockPinType]
  rw [← ht]
  simp only [blockConditionalRatio, blockInclusionFactor, blockRatioOI,
    outgoing_insert_count net _ e he' b, incoming_insert_count net _ e he' b,
    outgoing_insert_count net A e he b, incoming_insert_count net A e he b,
    outgoing_insert_count net A f hf b, incoming_insert_count net A f hf b,
    hes, hfs, het, hft, ite_true, ite_false, Nat.add_zero]

omit [Fintype B] in
theorem blockConditionalRatio_II (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (b : B) (het : net.requester e = some b) (hft : net.requester f = some b) :
    blockConditionalRatio net h A e f b =
      1-conditionalII (blockPinType net.source net.requester A b) h := by
  have hes : net.source e ≠ b := by intro he'; exact net.noLoop e (by simpa [he'] using het)
  have hfs : net.source f ≠ b := by intro hf'; exact net.noLoop f (by simpa [hf'] using hft)
  have he' : e ∉ insert f A := by simp [he, hef]
  have hc := local_pair_capacities net A e f he hf hef b
  simp only [hes, hfs, het, hft, ite_true, ite_false, Nat.add_zero] at hc
  have hp := pinTypeOf_counts (outgoingEdges net.source A b).card
    (incomingEdges net.requester A b).card (by omega)
  have ht := block_ratio_II_of_type (blockPinType net.source net.requester A b) h h0
    (by simpa [blockPinType, hp.1, hp.2, Nat.add_assoc] using hc.2)
  simp only [blockPinType, hp.1, hp.2] at ht
  simp only [blockPinType]
  rw [← ht]
  simp only [blockConditionalRatio, blockInclusionFactor, blockRatioII,
    outgoing_insert_count net _ e he' b, incoming_insert_count net _ e he' b,
    outgoing_insert_count net A e he b, incoming_insert_count net A e he b,
    outgoing_insert_count net A f hf b, incoming_insert_count net A f hf b,
    hes, hfs, het, hft, ite_true, ite_false, Nat.add_zero, Nat.add_assoc]
  ring

theorem globalConditionalRatio_private (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (ht : net.requester e = none) :
    globalConditionalRatio net h A e f = blockConditionalRatio net h A e f (net.source e) := by
  rw [globalConditionalRatio_factorization net h h0 A e f he hf hef]
  apply Finset.prod_eq_single (net.source e)
  · intro b _ hb
    exact blockConditionalRatio_inactive net h h0 A e f he hef b (Ne.symm hb) (by simp [ht])
  · simp

theorem globalConditionalRatio_shared (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (b : B) (ht : net.requester e = some b) :
    globalConditionalRatio net h A e f =
      blockConditionalRatio net h A e f (net.source e) * blockConditionalRatio net h A e f b := by
  have hne : net.source e ≠ b := by intro hs; exact net.noLoop e (by simpa [hs] using ht)
  rw [globalConditionalRatio_factorization net h h0 A e f he hf hef]
  calc
    _ = ∏ a ∈ ({net.source e, b} : Finset B), blockConditionalRatio net h A e f a := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro a _ ha
      have has : net.source e ≠ a := by intro hx; apply ha; simp [hx]
      have hab : b ≠ a := by intro hx; apply ha; simp [hx]
      exact blockConditionalRatio_inactive net h h0 A e f he hef a has (by simpa [ht] using hab)
    _ = _ := by simp [hne]

def sourcePairFactor (net : RedirectionIncidence E B) (h : ℝ) (A : Finset E) (e f : E) : ℝ :=
  if net.source f = net.source e then
    1+conditionalOO (blockPinType net.source net.requester A (net.source e)) h
  else if net.requester f = some (net.source e) then
    1+conditionalOI (blockPinType net.source net.requester A (net.source e)) h else 1

def requesterPairFactor (net : RedirectionIncidence E B) (h : ℝ) (A : Finset E) (f : E) (b : B) : ℝ :=
  if net.source f = b then 1+conditionalOI (blockPinType net.source net.requester A b) h
  else if net.requester f = some b then 1-conditionalII (blockPinType net.source net.requester A b) h else 1

omit [Fintype B] in
theorem sourcePairFactor_exact (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) :
    blockConditionalRatio net h A e f (net.source e) = sourcePairFactor net h A e f := by
  unfold sourcePairFactor
  split_ifs with hs ht
  · exact blockConditionalRatio_OO net h h0 A e f he hf hef _ rfl hs
  · exact blockConditionalRatio_OI net h h0 A e f he hf hef _ rfl ht
  · rw [blockConditionalRatio_symmetric]
    exact blockConditionalRatio_inactive net h h0 A f e hf (Ne.symm hef) _ hs ht

omit [Fintype B] in
theorem requesterPairFactor_exact (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h)
    (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (b : B) (het : net.requester e = some b) :
    blockConditionalRatio net h A e f b = requesterPairFactor net h A f b := by
  unfold requesterPairFactor
  split_ifs with hs ht
  · rw [blockConditionalRatio_symmetric]
    exact blockConditionalRatio_OI net h h0 A f e hf he (Ne.symm hef) b hs het
  · exact blockConditionalRatio_II net h h0 A e f he hf hef b het ht
  · rw [blockConditionalRatio_symmetric]
    exact blockConditionalRatio_inactive net h h0 A f e hf (Ne.symm hef) b hs ht

theorem globalConditionalRatio_shared_factors (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (A : Finset E) (e f : E)
    (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) (b : B) (het : net.requester e = some b) :
    globalConditionalRatio net h A e f = sourcePairFactor net h A e f * requesterPairFactor net h A f b := by
  rw [globalConditionalRatio_shared net h h0 A e f he hf hef b het,
    sourcePairFactor_exact net h h0 A e f he hf hef,
    requesterPairFactor_exact net h h0 A e f he hf hef b het]

end PoissonReserve.R019
