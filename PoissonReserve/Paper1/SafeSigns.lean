module

public import PoissonReserve.Paper1.CoefCompare
public import PoissonReserve.Paper1.ReserveBridge

/-!
# P3: signs of the conditional matrix at safe edges (R035 §1)

An edge is *safe* if it is private or the only incoming incidence of its receiver in the whole
support. For the topology tensor `q = topologyArray net (blockMu o net) h`, `0 ≤ h ≤ 1`, and an
unpinned safe `f`:

* `M_A(e,f) ≤ 0` for every other unpinned `e` (`condMatrix_le_zero`);
* `M_A(e,f) ≤ -1/2` if `e` and `f` leave the same block (`condMatrix_same_source`);
* if `e` is safe as well and they leave different blocks, `M_A(e,f) ≤ -c` for each OI incidence
  between them, whenever `c ≤ x/2`, `x = h/(3+h)` (`condMatrix_cross`).
-/

@[expose] public section


set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

theorem one_add_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := ih fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have h2 := ha i (Finset.mem_insert_self i s)
    have h3 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j hj => ha j (Finset.mem_insert_of_mem hj)
    nlinarith

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] {o : Bool}
variable (net : RedirectionIncidence E B)

/-- `e` is private, or the only incoming incidence of its receiver. -/
def Safe (e : E) : Prop :=
  ∀ f, net.requester e ≠ none → net.requester f = net.requester e → f = e

open Classical in
/-- Unpinned safe edges. -/
def safeSet (A : Finset E) : Finset E := Aᶜ.filter (Safe net)

theorem mem_safeSet {A : Finset E} {e : E} : e ∈ safeSet net A ↔ e ∉ A ∧ Safe net e := by
  unfold safeSet; simp [Finset.mem_filter, Finset.mem_compl]

theorem safe_in_card {e : E} {b : B} (he : Safe net e) (hb : net.requester e = some b) :
    (incomingEdges net.requester Finset.univ b).card = 1 := by
  rw [Finset.card_eq_one]; refine ⟨e, ?_⟩
  ext f
  simp only [incomingEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hf; exact he f (by simp [hb]) (by rw [hf, hb])
  · rintro rfl; exact hb

theorem pinOut_lt (A : Finset E) (e : E) (he : e ∉ A) :
    pinOut net A (net.source e) < (outgoingEdges net.source Finset.univ (net.source e)).card := by
  unfold pinOut outgoingEdges
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ A))]
  exact ⟨e, by simp, by simp [he]⟩

theorem pinIn_lt (A : Finset E) (e : E) (b : B) (he : e ∉ A) (hb : net.requester e = some b) :
    pinIn net A b < (incomingEdges net.requester Finset.univ b).card := by
  unfold pinIn incomingEdges
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ A))]
  exact ⟨e, by simp [hb], by simp [he]⟩

theorem pinIn_le (A : Finset E) (b : B) :
    pinIn net A b ≤ (incomingEdges net.requester Finset.univ b).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))

theorem pinOut_add_two (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (hs : net.source f = net.source e) :
    pinOut net A (net.source e) + 2 ≤
      (outgoingEdges net.source Finset.univ (net.source e)).card := by
  unfold pinOut outgoingEdges
  have hsub : insert e (insert f (A.filter fun g => net.source g = net.source e)) ⊆
      Finset.univ.filter fun g => net.source g = net.source e := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rcases hg with rfl | rfl | ⟨_, hg⟩
    · rfl
    · exact hs
    · exact hg
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hef, he]),
    Finset.card_insert_of_notMem (by simp [hf])] at this
  omega

theorem blockMu_le (b : B) : blockMu o net b ≤ 53/100 := by
  unfold blockMu; split_ifs
  · exact (topologyCoeff_bounds _).2
  · norm_num

theorem blockMu_half (b : B) (h : 2 ≤ (incomingEdges net.requester Finset.univ b).card) :
    blockMu o net b = 1/2 := by
  unfold blockMu FullOOI; rw [ite_eq_right]; omega

theorem condMatrix_eq (q : Finset E → ℝ) (A : Finset E) (e f : E) (hef : e ≠ f) :
    condMatrix q A e f = 1 - condRatio q A e f := by
  unfold condMatrix; rw [ite_eq_right hef]

section signs
variable {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
include h0 h1

/-- Output-output excess of two unpinned outputs of one block. -/
theorem oo_ge (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (hs : net.source f = net.source e) :
    1/2 ≤ excOO (topoFactor (blockMu o net (net.source e)) h) (pinOut net A (net.source e))
      (pinIn net A (net.source e)) := by
  have h2 := pinOut_add_two net A e f he hf hef hs
  have h3 := block_incidence_le net (net.source e)
  have h4 := block_out_le net (net.source e)
  have h5 := pinIn_le net A (net.source e)
  have hk : pinOut net A (net.source e) = 0 := by unfold pinOut at h2 ⊢; omega
  have hl : pinIn net A (net.source e) ≤ 1 := by unfold pinOut at h2; omega
  obtain ⟨x0, x1⟩ := timeX_bounds h h0 h1
  have m0 := blockMu_ge (o := o) net (net.source e)
  have m1 := blockMu_le (o := o) net (net.source e)
  rw [hk]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with hl | hl <;> rw [hl]
  · rw [excOO_00]
  · rw [excOO_01 _ _ h0]
    set μ := blockMu o net (net.source e)
    set x := timeX h
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have : 0 ≤ x * (2 - 2 * μ - μ ^ 2 * x) := mul_nonneg x0 (by nlinarith)
    nlinarith

/-- Output-input excess where an unpinned input meets an unpinned output. -/
theorem oi_nonneg (A : Finset E) (e f : E) (b : B) (he : e ∉ A) (hf : f ∉ A)
    (hse : net.source e = b) (hrf : net.requester f = some b) :
    0 ≤ excOI (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) := by
  have h2 := pinOut_lt net A e he
  rw [hse] at h2
  have h3 := pinIn_lt net A f b hf hrf
  have h4 := block_incidence_le net b
  have m0 := blockMu_ge (o := o) net b
  have m1 := blockMu_le (o := o) net b
  obtain ⟨n00, n10, n01, -⟩ := exc_nonneg h0 (blockMu o net b) m0 (by linarith) h1
  have hkl : pinOut net A b + pinIn net A b ≤ 1 := by unfold pinOut at h2 ⊢; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show pinIn net A b ≤ 1 by omega) with hl | hl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show pinOut net A b ≤ 1 by omega) with hk | hk
    · rw [hk, hl]; exact n00
    · rw [hk, hl]; exact n10
  · have hk : pinOut net A b = 0 := by omega
    rw [hk, hl]
    exact n01 (blockMu_half net b (by omega))

/-- Output-input excess at a safe receiver is at least `x/2`. -/
theorem oi_safe_ge (A : Finset E) (e f : E) (b : B) (he : e ∉ A) (hf : f ∉ A)
    (hre : net.requester e = some b) (hsafe : Safe net e) (hsf : net.source f = b) :
    timeX h / 2 ≤ excOI (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) := by
  have h2 := pinOut_lt net A f hf
  rw [hsf] at h2
  have h3 := pinIn_lt net A e b he hre
  rw [safe_in_card net hsafe hre] at h3
  have h4 := block_out_le net b
  have m0 := blockMu_ge (o := o) net b
  have m1 := blockMu_le (o := o) net b
  obtain ⟨x0, x1⟩ := timeX_bounds h h0 h1
  have hl : pinIn net A b = 0 := by omega
  rw [hl]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show pinOut net A b ≤ 1 by unfold pinOut at h2 ⊢; omega)
    with hk | hk <;> rw [hk]
  · rw [excOI_00 _ _ h0]; nlinarith
  · rw [excOI_10 _ _ h0, le_sub_iff_add_le, le_div_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg x0 x0]

/-- Every block factor of a pair with a safe second edge is at least one. -/
theorem blockRho_ge_one (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (hsf : Safe net f) (b : B) :
    1 ≤ blockRho net (fun b => topoFactor (blockMu o net b) h) A e f b := by
  have hg := topo_positiveFactors net (blockMu o net) (blockMu_ge net) h h0
  by_cases te : net.source e = b ∨ net.requester e = some b
  · by_cases tf : net.source f = b ∨ net.requester f = some b
    · rcases te with te | te <;> rcases tf with tf | tf
      · rw [blockRho_OO net _ A e f he hf hef b te tf]
        subst te
        have := oo_ge (o := o) net h0 h1 A e f he hf hef tf
        linarith
      · rw [blockRho_OI net _ A e f he hf hef b te tf]
        have := oi_nonneg (o := o) net h0 h1 A e f b he hf te tf
        linarith
      · rw [blockRho_symm, blockRho_OI net _ A f e hf he (Ne.symm hef) b tf te]
        have := oi_nonneg (o := o) net h0 h1 A f e b hf he tf te
        linarith
      · exact absurd (hsf e (by simp [tf]) (by rw [te, tf])) hef
    · push Not at tf
      rw [blockRho_symm, blockRho_inactive net _ hg A f e hf (Ne.symm hef) b tf.1 tf.2]
  · push Not at te
    rw [blockRho_inactive net _ hg A e f he hef b te.1 te.2]

/-- The conditional ratio as a product of block factors, each at least one. -/
theorem condRatio_ge (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (hsf : Safe net f) :
    1 + ∑ b, (blockRho net (fun b => topoFactor (blockMu o net b) h) A e f b - 1) ≤
      condRatio (topologyArray net (blockMu o net) h) A e f := by
  rw [topologyArray_eq_blockArray net _ h h0,
    condRatio_blocks net _ (by positivity) _
      (topo_positiveFactors net (blockMu o net) (blockMu_ge net) h h0) A e f he hf hef]
  have := one_add_sum_le_prod Finset.univ
    (fun b => blockRho net (fun b => topoFactor (blockMu o net b) h) A e f b - 1)
    fun b _ => sub_nonneg.2 (blockRho_ge_one net h0 h1 A e f he hf hef hsf b)
  simpa using this

/-- `M_A(e,f) ≤ 0` when `f` is safe. -/
theorem condMatrix_le_zero (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (hsf : Safe net f) : condMatrix (topologyArray net (blockMu o net) h) A e f ≤ 0 := by
  rw [condMatrix_eq _ _ _ _ hef]
  have := condRatio_ge (o := o) net h0 h1 A e f he hf hef hsf
  have hs : 0 ≤ ∑ b, (blockRho net (fun b => topoFactor (blockMu o net b) h) A e f b - 1) :=
    Finset.sum_nonneg fun b _ => sub_nonneg.2 (blockRho_ge_one net h0 h1 A e f he hf hef hsf b)
  linarith

/-- `M_A(e,f) ≤ -1/2` for two unpinned outputs of a block, `f` safe. -/
theorem condMatrix_same_source (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A)
    (hef : e ≠ f) (hsf : Safe net f) (hs : net.source f = net.source e) :
    condMatrix (topologyArray net (blockMu o net) h) A e f ≤ -1/2 := by
  rw [condMatrix_eq _ _ _ _ hef]
  have := condRatio_ge (o := o) net h0 h1 A e f he hf hef hsf
  have hb := Finset.single_le_sum (f := fun b =>
      blockRho net (fun b => topoFactor (blockMu o net b) h) A e f b - 1)
    (fun b _ => sub_nonneg.2 (blockRho_ge_one net h0 h1 A e f he hf hef hsf b))
    (Finset.mem_univ (net.source e))
  have h2 := oo_ge (o := o) net h0 h1 A e f he hf hef hs
  rw [blockRho_OO net _ A e f he hf hef _ rfl hs] at hb
  linarith

/-- OI incidences between two safe edges of different blocks. -/
theorem condMatrix_cross (A : Finset E) (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f)
    (hse : Safe net e) (hsf : Safe net f) (hs : net.source f ≠ net.source e) (c : ℝ)
    (hc : c ≤ timeX h / 2) :
    condMatrix (topologyArray net (blockMu o net) h) A e f ≤
      -(c * ((if net.requester e = some (net.source f) then 1 else 0) +
        (if net.requester f = some (net.source e) then 1 else 0))) := by
  rw [condMatrix_eq _ _ _ _ hef]
  have := condRatio_ge (o := o) net h0 h1 A e f he hf hef hsf
  set a := fun b => blockRho net (fun b => topoFactor (blockMu o net b) h) A e f b - 1 with ha
  have ha0 : ∀ b, 0 ≤ a b := fun b => sub_nonneg.2 (blockRho_ge_one net h0 h1 A e f he hf hef hsf b)
  have hpair : a (net.source f) + a (net.source e) ≤ ∑ b, a b := by
    rw [← Finset.sum_pair hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => ha0 b
  have hx0 := (timeX_bounds h h0 h1).1
  have k1 : c * (if net.requester e = some (net.source f) then 1 else 0) ≤ a (net.source f) := by
    split_ifs with hr
    · have := oi_safe_ge (o := o) net h0 h1 A e f _ he hf hr hse rfl
      rw [ha]; simp only
      rw [blockRho_symm, blockRho_OI net _ A f e hf he (Ne.symm hef) _ rfl hr]
      linarith
    · rw [mul_zero]; exact ha0 _
  have k2 : c * (if net.requester f = some (net.source e) then 1 else 0) ≤ a (net.source e) := by
    split_ifs with hr
    · have := oi_safe_ge (o := o) net h0 h1 A f e _ hf he hr hsf rfl
      rw [ha]; simp only
      rw [blockRho_OI net _ A e f he hf hef _ rfl hr]
      linarith
    · rw [mul_zero]; exact ha0 _
  linarith

end signs

end PoissonReserve.Paper1
