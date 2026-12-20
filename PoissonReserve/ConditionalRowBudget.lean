module

public import PoissonReserve.ConditionalInteractionBound


@[expose] public section

noncomputable section

open scoped BigOperators

namespace PoissonReserve.R019

open PoissonReserve.R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

omit [Fintype E] [DecidableEq E] in
theorem sum_indicator_constant (S : Finset E) (p : E → Prop) [DecidablePred p] (c : ℝ) :
    (∑ e ∈ S, if p e then c else 0) = ((S.filter p).card : ℝ)*c := by
  rw [← Finset.sum_filter]
  simp

omit [Fintype E] in
theorem card_sdiff_real (S T : Finset E) :
    ((S \ T).card : ℝ) = (S.card : ℝ)-((S ∩ T).card : ℝ) := by
  rw [Finset.card_sdiff, Finset.inter_comm]
  rw [Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]

omit [Fintype B] in
theorem shared_selector_sets (net : RedirectionIncidence E B) (A : Finset E)
    (e : E) (b : B) (het : net.requester e = some b) :
    let U := unpinnedEdges A
    let F := U.erase e
    let Z := incomingEdges net.requester U (net.source e)
    let Y := outgoingEdges net.source U b
    F.filter (fun f => net.source f = net.source e) = (outgoingEdges net.source U (net.source e)).erase e ∧
    F.filter (fun f => net.requester f = some (net.source e) ∧ net.source f ≠ b) = Z \ Y ∧
    F.filter (fun f => net.requester f = some (net.source e) ∧ net.source f = b) = Z ∩ Y ∧
    F.filter (fun f => net.source f = b ∧ net.requester f ≠ some (net.source e)) = Y \ Z ∧
    F.filter (fun f => net.requester f = some b) = (incomingEdges net.requester U b).erase e := by
  have hne : net.source e ≠ b := by intro hs; exact net.noLoop e (by simpa [hs] using het)
  have hloop := net.noLoop e
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext f
    by_cases hfe : f = e
    · subst f
      simp [outgoingEdges, incomingEdges, hloop, hne]
    · simp only [outgoingEdges, incomingEdges, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_sdiff, Finset.mem_inter]
      tauto

omit [Fintype B] in
theorem shared_numerator_sum (net : RedirectionIncidence E B) (h : ℝ) (A : Finset E)
    (e : E) (b : B) (het : net.requester e = some b) :
    let U := unpinnedEdges A
    let O := (outgoingEdges net.source U (net.source e)).erase e
    let Z := incomingEdges net.requester U (net.source e)
    let Y := outgoingEdges net.source U b
    let V := (incomingEdges net.requester U b).erase e
    (∑ f ∈ U.erase e, sharedInteractionNumerator net h A e f b) =
      edgeWeight net A e * conditionalIncidenceBudget
        (blockPinType net.source net.requester A (net.source e))
        (blockPinType net.source net.requester A b)
        O.card Z.card Y.card V.card (Z ∩ Y).card h := by
  dsimp only
  obtain ⟨hO, hZ, hQ, hY, hV⟩ := shared_selector_sets net A e b het
  simp only [sharedInteractionNumerator, Finset.sum_add_distrib]
  simp_rw [sum_indicator_constant]
  rw [hO, hZ, hQ, hY, hV, card_sdiff_real, card_sdiff_real]
  rw [Finset.inter_comm (outgoingEdges net.source (unpinnedEdges A) b)]
  unfold conditionalIncidenceBudget edgeWeight
  have hw : (optimizedWeight (blockPinType net.source net.requester A (net.source e)) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (optimized_weight_bounds _).1
  field_simp

/-- A finite local certificate, independent of the size and topology of the network. -/
def LocalIncidenceBudgetBound (h θ : ℝ) : Prop :=
  ∀ (i j : PinType) (o z y v q : ℕ), IncidenceAdmissible i j o z y v q →
    conditionalIncidenceBudget i j o z y v q h ≤ θ

theorem shared_conditional_row_budget_of_local (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (θ : ℝ)
    (hbound : LocalIncidenceBudgetBound h θ) (A : Finset E) (e : E) (he : e ∉ A)
    (b : B) (het : net.requester e = some b) :
    (∑ f ∈ (unpinnedEdges A).erase e,
      |globalConditionalRatio net h A e f-1| * (edgeWeight net A f/edgeWeight net A e)) ≤ θ := by
  have hw : 0 < edgeWeight net A e := (edgeWeight_bounds net A e).1
  have hsum : (∑ f ∈ (unpinnedEdges A).erase e,
      |globalConditionalRatio net h A e f-1| * edgeWeight net A f) ≤
      ∑ f ∈ (unpinnedEdges A).erase e, sharedInteractionNumerator net h A e f b := by
    apply Finset.sum_le_sum
    intro f hf
    have hfe := (Finset.mem_erase.mp hf).1
    have hfA := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hf).2).2
    exact shared_interaction_bound net h h0 h1 A e f he hfA (Ne.symm hfe) b het
  rw [shared_numerator_sum net h A e b het] at hsum
  have hbudget := hbound _ _ _ _ _ _ _ (shared_incidence_pattern net.source net.requester
    net.noLoop net.column net.slot net.columnInjective net.rowInjective A e b he het)
  have hbound := mul_le_mul_of_nonneg_left hbudget (le_of_lt hw)
  have hfull := le_trans hsum hbound
  have hid : (∑ f ∈ (unpinnedEdges A).erase e,
      |globalConditionalRatio net h A e f-1| * (edgeWeight net A f/edgeWeight net A e)) =
      (∑ f ∈ (unpinnedEdges A).erase e,
        |globalConditionalRatio net h A e f-1| * edgeWeight net A f) / edgeWeight net A e := by
    simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [hid]
  apply (div_le_iff₀ hw).2
  nlinarith


omit [Fintype B] in
theorem private_selector_sets (net : RedirectionIncidence E B) (A : Finset E) (e : E) :
    let U := unpinnedEdges A
    (U.erase e).filter (fun f => net.source f = net.source e) =
      (outgoingEdges net.source U (net.source e)).erase e ∧
    (U.erase e).filter (fun f => net.requester f = some (net.source e)) =
      incomingEdges net.requester U (net.source e) := by
  dsimp only
  have hloop := net.noLoop e
  constructor
  all_goals
    ext f
    by_cases hfe : f = e
    · subst f
      simp [outgoingEdges, incomingEdges, hloop]
    · simp only [outgoingEdges, incomingEdges, Finset.mem_filter, Finset.mem_erase]
      tauto

omit [Fintype B] in
theorem private_numerator_sum (net : RedirectionIncidence E B) (h : ℝ) (A : Finset E) (e : E) :
    let U := unpinnedEdges A
    (∑ f ∈ U.erase e, privateInteractionNumerator net h A e f) =
      edgeWeight net A e * conditionalIncidenceBudget
        (blockPinType net.source net.requester A (net.source e)) 5
        ((outgoingEdges net.source U (net.source e)).erase e).card
        (incomingEdges net.requester U (net.source e)).card 0 0 0 h := by
  dsimp only
  obtain ⟨hO, hZ⟩ := private_selector_sets net A e
  simp only [privateInteractionNumerator, Finset.sum_add_distrib]
  simp_rw [sum_indicator_constant]
  rw [hO, hZ]
  unfold conditionalIncidenceBudget edgeWeight
  have hw : (optimizedWeight (blockPinType net.source net.requester A (net.source e)) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (optimized_weight_bounds _).1
  field_simp
  ring

theorem private_conditional_row_budget_of_local (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (θ : ℝ)
    (hbound : LocalIncidenceBudgetBound h θ) (A : Finset E) (e : E) (he : e ∉ A)
    (het : net.requester e = none) :
    (∑ f ∈ (unpinnedEdges A).erase e,
      |globalConditionalRatio net h A e f-1| * (edgeWeight net A f/edgeWeight net A e)) ≤ θ := by
  have hw : 0 < edgeWeight net A e := (edgeWeight_bounds net A e).1
  have hsum : (∑ f ∈ (unpinnedEdges A).erase e,
      |globalConditionalRatio net h A e f-1| * edgeWeight net A f) ≤
      ∑ f ∈ (unpinnedEdges A).erase e, privateInteractionNumerator net h A e f := by
    apply Finset.sum_le_sum
    intro f hf
    have hfe := (Finset.mem_erase.mp hf).1
    have hfA := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hf).2).2
    exact private_interaction_bound net h h0 h1 A e f he hfA (Ne.symm hfe) het
  rw [private_numerator_sum net h A e] at hsum
  have hout := source_column_capacity net.source net.column net.columnInjective (net.source e)
  have hall : (outgoingEdges net.source Finset.univ (net.source e)).card +
      (incomingEdges net.requester Finset.univ (net.source e)).card ≤ 3 := by
    rw [outgoing_incoming_card net.source net.requester net.noLoop]
    exact block_row_capacity net.source net.requester net.slot net.rowInjective (net.source e)
  have hbudget := hbound _ _ _ _ _ _ _
    (source_only_incidence_pattern net.source net.requester A e he hout hall)
  have hbound := mul_le_mul_of_nonneg_left hbudget (le_of_lt hw)
  have hfull := le_trans hsum hbound
  have hid : (∑ f ∈ (unpinnedEdges A).erase e,
      |globalConditionalRatio net h A e f-1| * (edgeWeight net A f/edgeWeight net A e)) =
      (∑ f ∈ (unpinnedEdges A).erase e,
        |globalConditionalRatio net h A e f-1| * edgeWeight net A f) / edgeWeight net A e := by
    simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [hid]
  apply (div_le_iff₀ hw).2
  nlinarith

/-- Transfer a local finite table bound to the actual conditional row sums. -/
theorem redirection_conditional_row_budget_of_local (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (θ : ℝ)
    (hbound : LocalIncidenceBudgetBound h θ) (A : Finset E) (e : E) (he : e ∉ A) :
    (∑ f ∈ (unpinnedEdges A).erase e,
      |globalConditionalRatio net h A e f-1| * (edgeWeight net A f/edgeWeight net A e)) ≤ θ := by
  cases het : net.requester e with
  | none => exact private_conditional_row_budget_of_local net h h0 h1 θ hbound A e he het
  | some b => exact shared_conditional_row_budget_of_local net h h0 h1 θ hbound A e he b het

/-- The weighted conditional row budget for the concrete finite redirection law,
for every pinning, real interpolation parameter and compatible incidence network. -/
theorem redirection_conditional_row_budget (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (A : Finset E) (e : E) (he : e ∉ A) :
    (∑ f ∈ (unpinnedEdges A).erase e,
      |globalConditionalRatio net h A e f-1| * (edgeWeight net A f/edgeWeight net A e)) ≤ 241/252 := by
  apply redirection_conditional_row_budget_of_local net h h0 h1 (241/252) _ A e he
  intro i j o z y v q hadm
  exact conditional_incidence_budget i j o z y v q h h0 h1 hadm

end PoissonReserve.R019
