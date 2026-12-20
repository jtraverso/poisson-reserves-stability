module

public import PoissonReserve.RedirectionCurvature
public import PoissonReserve.ArrayDegreeTwo


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018

def degreeTwoParameter (h : ℝ) : ℝ := h/(2*(3+h))
def degreeTwoBudget (h : ℝ) : ℝ := 1/2+3*degreeTwoParameter h+degreeTwoParameter h^2

theorem degreeTwoParameter_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ degreeTwoParameter h ∧ degreeTwoParameter h ≤ 1/8 := oi_A_bounds h h0 h1

theorem empty_incidence_scalar_budget (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1/8)
    (o z y v q : ℕ) (ho : o ≤ 1) (hoz : o+z ≤ 2) (hyv : y+v ≤ 2) (hqz : q ≤ z) :
    (o : ℝ)/2+u*((z : ℝ)+y)+u^2*q+4*u^2*v ≤ 1/2+3*u+u^2 := by
  have ho' : (o : ℝ) ≤ 1 := by exact_mod_cast ho
  have hoz' : (o : ℝ)+z ≤ 2 := by exact_mod_cast hoz
  have hyv' : (y : ℝ)+v ≤ 2 := by exact_mod_cast hyv
  have hqz' : (q : ℝ) ≤ z := by exact_mod_cast hqz
  have hu2 : u^2 ≤ u/8 := by nlinarith
  have h1 := mul_nonneg (show 0 ≤ 1/2-u-u^2 by nlinarith) (show 0 ≤ 1-(o : ℝ) by linarith)
  have h2 := mul_nonneg (show 0 ≤ u+u^2 by positivity) (show 0 ≤ 2-(o : ℝ)-z by linarith)
  have h3 := mul_nonneg hu0 (show 0 ≤ 2-(y : ℝ)-v by linarith)
  have h4 := mul_nonneg (sq_nonneg u) (show 0 ≤ (z : ℝ)-q by linarith)
  have h5 := mul_nonneg (show 0 ≤ u-4*u^2 by nlinarith) (Nat.cast_nonneg v : (0 : ℝ) ≤ v)
  nlinarith

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

omit [Fintype E] [Fintype B] [DecidableEq E] in
theorem empty_blockPinType (net : RedirectionIncidence E B) (b : B) :
    blockPinType net.source net.requester ∅ b = 0 := by
  simp [blockPinType, outgoingEdges, incomingEdges, pinTypeOf]

def emptySharedNumerator (net : RedirectionIncidence E B) (u : ℝ) (e f : E) (b : B) : ℝ :=
  (if net.source f = net.source e then 1/2 else 0) +
  (if net.requester f = some (net.source e) then u else 0) +
  (if net.source f = b then u else 0) +
  (if net.requester f = some (net.source e) ∧ net.source f = b then u^2 else 0) +
  (if net.requester f = some b then 4*u^2 else 0)

def emptyPrivateNumerator (net : RedirectionIncidence E B) (u : ℝ) (e f : E) : ℝ :=
  (if net.source f = net.source e then 1/2 else 0) +
  (if net.requester f = some (net.source e) then u else 0)

theorem empty_shared_interaction_bound (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (e f : E) (hef : e ≠ f)
    (b : B) (het : net.requester e = some b) :
    |globalConditionalRatio net h ∅ e f-1| ≤ emptySharedNumerator net (degreeTwoParameter h) e f b := by
  let u := degreeTwoParameter h
  obtain ⟨hu0, hu1⟩ := degreeTwoParameter_bounds h h0 h1
  change 0 ≤ u at hu0
  change u ≤ 1/8 at hu1
  have hne : net.source e ≠ b := by intro hs; exact net.noLoop e (by simpa [hs] using het)
  have hloop := net.noLoop f
  have hii : conditionalII (0 : PinType) h = 4*u^2 := by
    have hd : 3+h ≠ 0 := by linarith
    change h^2/(3+h)^2 = 4*u^2
    dsimp only [u, degreeTwoParameter]
    field_simp
    ring
  have hoo := oo_ii_absolute_bound (1/2 : ℝ) (4*u^2) (by norm_num) (by positivity)
    (by dsimp [u]; nlinarith)
  have hrev := oi_oi_absolute_identity u u hu0 hu0
  rw [globalConditionalRatio_shared_factors net h h0 ∅ e f (by simp) (by simp) hef b het]
  simp only [sourcePairFactor, requesterPairFactor, empty_blockPinType,
    conditionalOO, conditionalOI, hii]
  change |(if net.source f = net.source e then 1+(1/2 : ℝ)
    else if net.requester f = some (net.source e) then 1+u else 1) *
      (if net.source f = b then 1+u else if net.requester f = some b then 1-4*u^2 else 1)-1| ≤
        emptySharedNumerator net u e f b
  by_cases hsI : net.source f = net.source e <;>
    by_cases htI : net.requester f = some (net.source e) <;>
    by_cases hsJ : net.source f = b <;>
    by_cases htJ : net.requester f = some b
  all_goals simp_all [emptySharedNumerator, abs_of_nonneg hu0, abs_of_nonneg (sq_nonneg u)]
  all_goals nlinarith

theorem empty_private_interaction_bound (net : RedirectionIncidence E B) (h : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (e f : E) (hef : e ≠ f) (het : net.requester e = none) :
    |globalConditionalRatio net h ∅ e f-1| ≤ emptyPrivateNumerator net (degreeTwoParameter h) e f := by
  have hu := (degreeTwoParameter_bounds h h0 h1).1
  dsimp only [degreeTwoParameter] at hu
  have hloop := net.noLoop f
  rw [globalConditionalRatio_private net h h0 ∅ e f (by simp) (by simp) hef het,
    sourcePairFactor_exact net h h0 ∅ e f (by simp) (by simp) hef]
  simp only [sourcePairFactor, empty_blockPinType, conditionalOO, conditionalOI]
  by_cases hs : net.source f = net.source e <;>
    by_cases ht : net.requester f = some (net.source e)
  all_goals simp_all [emptyPrivateNumerator, degreeTwoParameter, abs_of_nonneg hu]

omit [Fintype B] in
theorem empty_shared_numerator_sum (net : RedirectionIncidence E B) (u : ℝ)
    (e : E) (b : B) (het : net.requester e = some b) :
    (∑ f ∈ Finset.univ.erase e, emptySharedNumerator net u e f b) =
      (((outgoingEdges net.source Finset.univ (net.source e)).erase e).card : ℝ)/2 +
      u * ((incomingEdges net.requester Finset.univ (net.source e)).card +
        (outgoingEdges net.source Finset.univ b).card) +
      u^2 * ((incomingEdges net.requester Finset.univ (net.source e) ∩
        outgoingEdges net.source Finset.univ b).card : ℝ) +
      4*u^2 * (((incomingEdges net.requester Finset.univ b).erase e).card : ℝ) := by
  have hne : net.source e ≠ b := by intro hs; exact net.noLoop e (by simpa [hs] using het)
  obtain ⟨hO, _, hQ, _, hV⟩ := shared_selector_sets net ∅ e b het
  simp only [unpinnedEdges, Finset.sdiff_empty] at hO hQ hV
  have hZ : (Finset.univ.erase e).filter (fun f => net.requester f = some (net.source e)) =
      incomingEdges net.requester Finset.univ (net.source e) := by
    ext f
    by_cases hfe : f = e
    · subst f
      simp [incomingEdges, net.noLoop e]
    · simp [incomingEdges, hfe]
  have hY : (Finset.univ.erase e).filter (fun f => net.source f = b) =
      outgoingEdges net.source Finset.univ b := by
    ext f
    by_cases hfe : f = e
    · subst f
      simp [outgoingEdges, hne]
    · simp [outgoingEdges, hfe]
  simp only [emptySharedNumerator, Finset.sum_add_distrib]
  simp_rw [sum_indicator_constant]
  rw [hO, hZ, hY, hQ, hV]
  ring

omit [Fintype B] in
theorem empty_private_numerator_sum (net : RedirectionIncidence E B) (u : ℝ) (e : E) :
    (∑ f ∈ Finset.univ.erase e, emptyPrivateNumerator net u e f) =
      (((outgoingEdges net.source Finset.univ (net.source e)).erase e).card : ℝ)/2 +
      u * (incomingEdges net.requester Finset.univ (net.source e)).card := by
  obtain ⟨hO, hZ⟩ := private_selector_sets net ∅ e
  simp only [unpinnedEdges, Finset.sdiff_empty] at hO hZ
  simp only [emptyPrivateNumerator, Finset.sum_add_distrib]
  simp_rw [sum_indicator_constant]
  rw [hO, hZ]
  ring

theorem redirection_empty_row_budget (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (e : E) :
    (∑ f ∈ Finset.univ.erase e, |globalConditionalRatio net h ∅ e f-1|) ≤ degreeTwoBudget h := by
  obtain ⟨hu0, hu1⟩ := degreeTwoParameter_bounds h h0 h1
  cases het : net.requester e with
  | some b =>
      have hsum : (∑ f ∈ Finset.univ.erase e, |globalConditionalRatio net h ∅ e f-1|) ≤
          ∑ f ∈ Finset.univ.erase e, emptySharedNumerator net (degreeTwoParameter h) e f b := by
        apply Finset.sum_le_sum
        intro f hf
        exact empty_shared_interaction_bound net h h0 h1 e f
          (Ne.symm (Finset.mem_erase.mp hf).1) b het
      rw [empty_shared_numerator_sum net _ e b het] at hsum
      have hp := shared_incidence_pattern net.source net.requester net.noLoop net.column net.slot
        net.columnInjective net.rowInjective ∅ e b (by simp) het
      simp only [empty_blockPinType] at hp
      norm_num [IncidenceAdmissible, pinnedOutgoing, pinnedIncoming, unpinnedEdges] at hp
      rcases hp with ⟨ho, hoz, _, hyv, hqz, _⟩
      exact hsum.trans (empty_incidence_scalar_budget _ hu0 hu1 _ _ _ _ _ (by omega)
        (by omega) (by omega) hqz)
  | none =>
      have hsum : (∑ f ∈ Finset.univ.erase e, |globalConditionalRatio net h ∅ e f-1|) ≤
          ∑ f ∈ Finset.univ.erase e, emptyPrivateNumerator net (degreeTwoParameter h) e f := by
        apply Finset.sum_le_sum
        intro f hf
        exact empty_private_interaction_bound net h h0 h1 e f
          (Ne.symm (Finset.mem_erase.mp hf).1) het
      rw [empty_private_numerator_sum] at hsum
      have hout := source_column_capacity net.source net.column net.columnInjective (net.source e)
      have hall : (outgoingEdges net.source Finset.univ (net.source e)).card +
          (incomingEdges net.requester Finset.univ (net.source e)).card ≤ 3 := by
        rw [outgoing_incoming_card net.source net.requester net.noLoop]
        exact block_row_capacity net.source net.requester net.slot net.rowInjective _
      have hp := source_only_incidence_pattern net.source net.requester ∅ e (by simp) hout hall
      simp only [empty_blockPinType] at hp
      norm_num [IncidenceAdmissible, pinnedOutgoing, pinnedIncoming, unpinnedEdges] at hp
      have hb := empty_incidence_scalar_budget (degreeTwoParameter h) hu0 hu1
        ((outgoingEdges net.source Finset.univ (net.source e)).erase e).card
        (incomingEdges net.requester Finset.univ (net.source e)).card 0 0 0
        (by omega) (by omega) (by omega) (by omega)
      simpa [degreeTwoBudget] using hsum.trans (by simpa using hb)

theorem degreeTwoBudget_bounds (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ degreeTwoBudget h ∧ degreeTwoBudget h ≤ 57/64 := by
  obtain ⟨hu0, hu1⟩ := degreeTwoParameter_bounds h h0 h1
  unfold degreeTwoBudget
  constructor
  · positivity
  · nlinarith

theorem redirection_degree_two (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : 1 ≤ Fintype.card B) (b : E → ℝ) :
    2 * arrayCoefficient (redirectionInclusion net h) b 2 ≤
      (1-(1/2-3*degreeTwoParameter h-degreeTwoParameter h^2)/(2*(Fintype.card B : ℝ))) *
        (((3+h)/18)*(∑ e, b e))^2 := by
  have hθ := degreeTwoBudget_bounds h h0 h1
  have hs' : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast hs
  have hcard := compatible_support_rank net.source net.column net.columnInjective
  have hbound := array_degree_two_of_budget (redirectionInclusion net h) b
    (2*(Fintype.card B : ℝ)) (degreeTwoBudget h) (fun _ => 1)
    (redirectionInclusion_empty net h h0 h1)
    (fun e => redirectionInclusion_positive net h h0 (insert e.val ∅))
    (by linarith) hθ.1 (by linarith) (by
      rw [card_unpinned_subtype]
      simpa using (show (Fintype.card E : ℝ) ≤ 2*(Fintype.card B : ℝ) by exact_mod_cast hcard))
    (fun _ => by norm_num) (by
      intro e
      change (∑ f ∈ Finset.univ.erase e,
        |globalConditionalRatio net h ∅ e.val f.val-1| * (1/1)) ≤ degreeTwoBudget h
      simp only [div_self (by norm_num : (1 : ℝ) ≠ 0), mul_one]
      rw [sum_unpinned_erase ∅ e (fun f => |globalConditionalRatio net h ∅ e.val f-1|)]
      simpa [unpinnedEdges] using redirection_empty_row_budget net h h0 h1 e.val)
  have hfirst : arrayCoefficient (redirectionInclusion net h) b 1 = ((3+h)/18)*(∑ e, b e) := by
    rw [arrayCoefficient_one]
    simp_rw [redirectionInclusion_singleton net h]
    rw [← Finset.sum_mul, mul_comm]
  rw [hfirst] at hbound
  convert hbound using 2
  unfold degreeTwoBudget
  ring

theorem degreeTwo_reserve_lower (h s : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : 0 < s) :
    7/(128*s) ≤ (1/2-3*degreeTwoParameter h-degreeTwoParameter h^2)/(2*s) := by
  have hb := (degreeTwoBudget_bounds h h0 h1).2
  unfold degreeTwoBudget at hb
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg hs.le (show 0 ≤ 1/2-3*degreeTwoParameter h-degreeTwoParameter h^2-7/64 by linarith)]

omit [Fintype E] [DecidableEq E] [DecidableEq B] in
theorem one_block_requester_none (net : RedirectionIncidence E B) (hs : Fintype.card B = 1) (e : E) :
    net.requester e = none := by
  have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  cases he : net.requester e with
  | none => rfl
  | some b =>
      exact (net.noLoop e (by simpa only [Subsingleton.elim b (net.source e)] using he)).elim

theorem redirection_one_block_row_budget (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : Fintype.card B = 1) (e : E) :
    (∑ f ∈ Finset.univ.erase e, |globalConditionalRatio net h ∅ e f-1|) ≤ 1/2 := by
  have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hsum : (∑ f ∈ Finset.univ.erase e, |globalConditionalRatio net h ∅ e f-1|) ≤
      ∑ _f ∈ Finset.univ.erase e, (1/2 : ℝ) := by
    apply Finset.sum_le_sum
    intro f hf
    have hp := empty_private_interaction_bound net h h0 h1 e f
      (Ne.symm (Finset.mem_erase.mp hf).1) (one_block_requester_none net hs e)
    simpa [emptyPrivateNumerator, Subsingleton.elim (net.source f) (net.source e),
      one_block_requester_none net hs f] using hp
  have hc := compatible_support_rank net.source net.column net.columnInjective
  rw [hs] at hc
  have hec := Finset.card_erase_add_one (Finset.mem_univ e)
  rw [Finset.card_univ] at hec
  have hcard : (((Finset.univ : Finset E).erase e).card : ℝ) ≤ 1 := by exact_mod_cast (show
      ((Finset.univ : Finset E).erase e).card ≤ 1 by omega)
  simpa using hsum.trans (by simpa using (mul_le_mul_of_nonneg_right hcard (by norm_num : (0 : ℝ) ≤ 1/2)))

theorem redirection_one_block_degree_two (net : RedirectionIncidence E B)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : Fintype.card B = 1) (b : E → ℝ) :
    2 * arrayCoefficient (redirectionInclusion net h) b 2 ≤
      (3/4 : ℝ) * (((3+h)/18)*(∑ e, b e))^2 := by
  have hcard := compatible_support_rank net.source net.column net.columnInjective
  rw [hs] at hcard
  have hbound := array_degree_two_of_budget (redirectionInclusion net h) b
    2 (1/2) (fun _ => 1) (redirectionInclusion_empty net h h0 h1)
    (fun e => redirectionInclusion_positive net h h0 (insert e.val ∅))
    (by norm_num) (by norm_num) (by norm_num) (by
      rw [card_unpinned_subtype]
      simpa using (show (Fintype.card E : ℝ) ≤ 2 by exact_mod_cast hcard))
    (fun _ => by norm_num) (by
      intro e
      change (∑ f ∈ Finset.univ.erase e,
        |globalConditionalRatio net h ∅ e.val f.val-1| * (1/1)) ≤ 1/2
      simp only [div_self (by norm_num : (1 : ℝ) ≠ 0), mul_one]
      rw [sum_unpinned_erase ∅ e (fun f => |globalConditionalRatio net h ∅ e.val f-1|)]
      simpa [unpinnedEdges] using redirection_one_block_row_budget net h h0 h1 hs e.val)
  have hfirst : arrayCoefficient (redirectionInclusion net h) b 1 = ((3+h)/18)*(∑ e, b e) := by
    rw [arrayCoefficient_one]
    simp_rw [redirectionInclusion_singleton net h]
    rw [← Finset.sum_mul, mul_comm]
  rw [hfirst] at hbound
  norm_num at hbound
  exact hbound

end PoissonReserve.R019
