module

public import PoissonReserve.Paper1.GroupUnits

/-!
# P3: the R038 affine reserve

Counting good, paired-good and sibling-good edges (R036 §1, R038 §1):

* `|good| ≥ |T ∩ shared| - #bad receivers`, at most `Δ + a + 2Δ` bad receivers;
* paired good edges lose at most the `Δ + a + 2Δ` unpaired ones;
* sibling good edges: at least `2B - 2((a - p) + 2Δ + 3Δ + a)`.

Each set `S` of safe shared edges carries `Z_S ≥ W₀ - 4(s - |S|)` of `v₀` on its receivers.
With `c = 3/25` and `h ≥ 49/50`, `sibling_reserve`: every capacity at `A` gives a feasible reserve
of mass at least

`(2+4c+2K₊-2σ)s + 8σB - (7+34c+23K+35η+47σ)Δ - (1+14c+9K+13η+17σ)a - (2-4c-2K₊-6σ)p`.
-/

@[expose] public section


set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
variable (net : RedirectionIncidence E B) (A : Finset E) (c : ℝ)

/-- `Z_S ≥ W₀ - 4(s - |S|)` for safe shared edges `S`. -/
theorem recv_sub_ge (hc : 0 ≤ c) (S : Finset E) (hS : S ⊆ safeSet net A)
    (hsh : ∀ e ∈ S, net.requester e ≠ none) :
    ∑ e ∈ safeSet net A, resIter net A c 1 e - 4 * ((Fintype.card B : ℝ) - S.card)
      ≤ ∑ f ∈ S, recvMass net A c f := by
  classical
  set T := safeSet net A
  set G : Finset B := Finset.univ.filter fun b => ∃ f ∈ S, net.requester f = some b
  have hGS : S.card ≤ G.card := by
    refine Finset.card_le_card_of_injOn (fun e => (net.requester e).getD (net.source e)) ?_ ?_
    · intro f hf
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hsh f hf)
      simp only [Finset.mem_coe, G, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f, hf, by rw [hb]; rfl⟩
    · intro f1 hf1 f2 hf2 heq
      obtain ⟨b1, hb1⟩ := Option.ne_none_iff_exists'.1 (hsh f1 hf1)
      obtain ⟨b2, hb2⟩ := Option.ne_none_iff_exists'.1 (hsh f2 hf2)
      simp only [hb1, hb2, Option.getD_some] at heq
      subst heq
      exact (((mem_safeSet net).1 (hS hf1)).2 f2 (by rw [hb1]; simp) (hb2.trans hb1.symm)).symm
  have hpt : ∀ g ∈ T, (if net.source g ∈ G then resIter net A c 1 g else 0) ≤
      ∑ f ∈ S, (if net.requester f = some (net.source g) then resIter net A c 1 g else 0) := by
    intro g _
    split_ifs with hg
    · obtain ⟨f, hf, hr⟩ := (Finset.mem_filter.1 hg).2
      refine le_trans (le_of_eq (by simp [hr]))
        (Finset.single_le_sum (f := fun f =>
          if net.requester f = some (net.source g) then resIter net A c 1 g else 0)
          (fun f _ => by split_ifs; exacts [resIter_nonneg net A c hc 1 g, le_rfl]) hf)
    · exact Finset.sum_nonneg fun f _ => by
        split_ifs; exacts [resIter_nonneg net A c hc 1 g, le_rfl]
  have hZ : ∑ f ∈ S, recvMass net A c f =
      ∑ g ∈ T, ∑ f ∈ S, (if net.requester f = some (net.source g) then resIter net A c 1 g
        else 0) := by
    unfold recvMass; exact Finset.sum_comm
  have hbad : ∑ g ∈ T, (if net.source g ∉ G then resIter net A c 1 g else 0) ≤
      4 * ((Fintype.card B : ℝ) - S.card) := by
    rw [← Finset.sum_filter]
    have hcard : (T.filter fun g => net.source g ∉ G).card ≤ 2 * (Gᶜ).card :=
      Finset.card_le_mul_card_image_of_maps_to
        (fun g hg => Finset.mem_compl.2 (Finset.mem_filter.1 hg).2) 2 fun b _ =>
          (Finset.card_le_card fun g hg => by
            simp only [outgoingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.1 hg).2).trans (block_out_le net b)
    have hc' := Finset.card_compl G
    have hGs : G.card ≤ Fintype.card B := Finset.card_le_univ G
    have h1 : ((T.filter fun g => net.source g ∉ G).card : ℝ) ≤
        2 * ((Fintype.card B : ℝ) - S.card) := by
      have : ((T.filter fun g => net.source g ∉ G).card : ℝ) ≤ 2 * ((Gᶜ).card : ℝ) := by
        exact_mod_cast hcard
      rw [hc', Nat.cast_sub hGs] at this
      have hG' : (S.card : ℝ) ≤ G.card := by exact_mod_cast hGS
      linarith
    calc (∑ g ∈ T.filter fun g => net.source g ∉ G, resIter net A c 1 g)
        ≤ ∑ _g ∈ T.filter fun g => net.source g ∉ G, (2:ℝ) :=
          Finset.sum_le_sum fun g _ => resIter_one_le net A c g
      _ = 2 * ((T.filter fun g => net.source g ∉ G).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by linarith
  have hW : ∑ g ∈ T, resIter net A c 1 g =
      ∑ g ∈ T, (if net.source g ∈ G then resIter net A c 1 g else 0) +
        ∑ g ∈ T, (if net.source g ∉ G then resIter net A c 1 g else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp_all
  rw [hZ]
  have := Finset.sum_le_sum hpt
  linarith

/-! ### Counting -/

/-- Safe unpinned outputs of the block `b`. -/
def outsB (b : B) : Finset E := (safeSet net A).filter fun h => net.source h = b

theorem outs_eq {e : E} {b : B} (hb : net.requester e = some b) : outs net A e = outsB net A b := by
  ext h; simp [outs, outsB, hb, eq_comm]

open Classical in
/-- Receivers without two safe unpinned outputs. -/
def badRecv : Finset B := Finset.univ.filter fun b => (outsB net A b).card ≠ 2

/-- Blocks with fewer than two outputs: at most `Δ`. -/
theorem lowOut_card :
    (Finset.univ.filter fun b : B => (outgoingEdges net.source Finset.univ b).card ≤ 1).card +
      Fintype.card E ≤ 2 * Fintype.card B := by
  classical
  have h2 := outgoing_card_sum net Finset.univ
  rw [Finset.card_filter]
  have h3 : ∀ b : B, (if (outgoingEdges net.source Finset.univ b).card ≤ 1 then 1 else 0) +
      (outgoingEdges net.source Finset.univ b).card ≤ 2 := by
    intro b
    have := block_out_le net b
    split_ifs <;> omega
  have h4 := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset B)) => h3 b
  rw [Finset.sum_add_distrib, h2] at h4
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
  simpa [mul_comm] using h4

/-- `#bad receivers ≤ Δ + a + 2Δ`. -/
theorem badRecv_card :
    (badRecv net A).card + Fintype.card E ≤
      2 * Fintype.card B + A.card + (unsafeEdges net).card := by
  classical
  have hsub : badRecv net A ⊆
      (Finset.univ.filter fun b : B => (outgoingEdges net.source Finset.univ b).card ≤ 1) ∪
        (A.image net.source ∪ (unsafeEdges net).image net.source) := by
    intro b hb
    have hb' : (outsB net A b).card ≠ 2 := (Finset.mem_filter.1 hb).2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    apply hb'
    have hout := block_out_le net b
    have heq : outsB net A b = outgoingEdges net.source Finset.univ b := by
      ext e
      simp only [outsB, outgoingEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_safeSet]
      constructor
      · exact fun h => h.2
      · intro hs
        refine ⟨⟨fun hA => h2 e hA hs, ?_⟩, hs⟩
        by_contra hu
        exact h3 e (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) hs
    rw [heq]; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (Finset.univ.filter fun b : B => (outgoingEdges net.source Finset.univ b).card ≤ 1)
    (A.image net.source ∪ (unsafeEdges net).image net.source)
  have h3 := Finset.card_union_le (A.image net.source) ((unsafeEdges net).image net.source)
  have h4 := Finset.card_image_le (s := A) (f := net.source)
  have h5 := Finset.card_image_le (s := unsafeEdges net) (f := net.source)
  have h6 := lowOut_card net
  omega

/-- Safe shared edges that are not good have bad receivers, injectively. -/
theorem notGood_card :
    ((safeSet net A).filter fun e => net.requester e ≠ none ∧ (outs net A e).card ≠ 2).card ≤
      (badRecv net A).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun e => (net.requester e).getD (net.source e)) ?_ ?_
  · intro f hf
    obtain ⟨hT, hs, h2⟩ := Finset.mem_filter.1 hf
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hs
    simp only [Finset.mem_coe, badRecv, Finset.mem_filter, Finset.mem_univ, true_and, hb,
      Option.getD_some]
    rwa [outs_eq net A hb] at h2
  · intro f1 hf1 f2 hf2 heq
    obtain ⟨hT1, hs1, -⟩ := Finset.mem_filter.1 hf1
    obtain ⟨-, hs2, -⟩ := Finset.mem_filter.1 hf2
    obtain ⟨b1, hb1⟩ := Option.ne_none_iff_exists'.1 hs1
    obtain ⟨b2, hb2⟩ := Option.ne_none_iff_exists'.1 hs2
    simp only [hb1, hb2, Option.getD_some] at heq
    subst heq
    exact (((mem_safeSet net).1 hT1).2 f2 (by rw [hb1]; simp) (hb2.trans hb1.symm)).symm

theorem good_shared {e : E} (he : e ∈ goodSet net A) : net.requester e ≠ none := by
  classical
  intro hn
  have h2 := (Finset.mem_filter.1 he).2
  have : outs net A e = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro h hh
    have := ((mem_outs net A).1 hh).2
    rw [hn] at this; simp at this
  rw [this] at h2; simp at h2

/-- `|good| + #bad ≥ |T ∩ shared|`. -/
theorem good_card :
    ((safeSet net A).filter fun e => net.requester e ≠ none).card ≤
      (goodSet net A).card + (badRecv net A).card := by
  classical
  set TS := (safeSet net A).filter fun e => net.requester e ≠ none
  have h1 := Finset.card_filter_add_card_filter_not (s := TS) (fun e => (outs net A e).card = 2)
  have h2 : (TS.filter fun e => (outs net A e).card = 2).card ≤ (goodSet net A).card :=
    Finset.card_le_card fun e he => by
      simp only [TS, Finset.mem_filter] at he
      exact Finset.mem_filter.2 ⟨he.1.1, he.2⟩
  have h3 : (TS.filter fun e => ¬ (outs net A e).card = 2).card ≤ (badRecv net A).card := by
    refine le_trans (Finset.card_le_card fun e he => ?_) (notGood_card net A)
    simp only [TS, Finset.mem_filter] at he ⊢
    exact ⟨he.1.1, he.1.2, he.2⟩
  omega

open Classical in
/-- Good edges paired at their source. -/
def pgood : Finset E := (goodSet net A).filter fun e => (mates net (safeSet net A) e).Nonempty

theorem pgood_card :
    (goodSet net A).card ≤ (pgood net A).card + (soleOut net).card + A.card +
      (unsafeEdges net).card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := goodSet net A)
    (fun e => (mates net (safeSet net A) e).Nonempty)
  have h2 : ((goodSet net A).filter fun e => ¬ (mates net (safeSet net A) e).Nonempty).card ≤
      (soleOut net).card + A.card + (unsafeEdges net).card :=
    le_trans (Finset.card_le_card fun e he => by
      simp only [goodSet, Finset.mem_filter] at he ⊢
      exact ⟨he.1.1, he.2⟩) (unpaired_card net A)
  unfold pgood
  omega

open Classical in
/-- Good edges whose block has two good edges. -/
def sgood : Finset E := (goodSet net A).filter fun e => (gd net A (net.source e)).card = 2

/-- Shared outputs of branch blocks: `2B` of them. -/
def branchOut : Finset E := (sharedEdges net).filter fun e => net.source e ∈ branchBlocks net

theorem branchOut_card : (branchOut net).card = 2 * (branchBlocks net).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := net.source) (s := branchOut net)
    (t := branchBlocks net) (by
      intro e he
      simp only [Finset.mem_coe] at he ⊢
      exact (Finset.mem_filter.1 he).2)]
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h2 := (Finset.mem_filter.1 hb).2
  rw [← h2]
  congr 1
  ext e
  simp only [branchOut, sharedOut, sharedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hs, -⟩, rfl⟩; exact ⟨rfl, hs⟩
  · rintro ⟨rfl, hs⟩; exact ⟨⟨hs, hb⟩, rfl⟩

theorem branch_all_shared {e g : E} (he : e ∈ branchOut net) (hs : net.source g = net.source e) :
    g ∈ branchOut net := by
  classical
  have hb := (Finset.mem_filter.1 he).2
  have h2 : (sharedOut net (net.source e)).card = 2 := (Finset.mem_filter.1 hb).2
  have hsub : sharedOut net (net.source e) ⊆ outgoingEdges net.source Finset.univ (net.source e) :=
    fun x hx => by
      simp only [sharedOut, Finset.mem_filter] at hx
      simp [outgoingEdges, hx.2.1]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h2]; exact block_out_le net _)
  have hg : g ∈ sharedOut net (net.source e) := by
    rw [heq]; simp [outgoingEdges, hs]
  simp only [sharedOut, Finset.mem_filter] at hg
  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.2.2⟩, hs ▸ hb⟩

theorem branch_other {e : E} (he : e ∈ branchOut net) :
    ∃ g, g ≠ e ∧ net.source g = net.source e := by
  classical
  have hb := (Finset.mem_filter.1 he).2
  have h2 : (sharedOut net (net.source e)).card = 2 := (Finset.mem_filter.1 hb).2
  obtain ⟨g, hg, hge⟩ := Finset.exists_mem_ne (by omega : 1 < (sharedOut net (net.source e)).card) e
  simp only [sharedOut, Finset.mem_filter] at hg
  exact ⟨g, hge, hg.2.1⟩

/-- Branch outputs that are not good: pinned, unsafe or with a bad receiver. -/
theorem branch_notGood_card :
    ((branchOut net).filter fun e => e ∉ goodSet net A).card ≤
      (A.filter fun e => net.requester e ≠ none).card + (unsafeEdges net).card +
        (badRecv net A).card := by
  classical
  have hsub : (branchOut net).filter (fun e => e ∉ goodSet net A) ⊆
      (A.filter fun e => net.requester e ≠ none) ∪ (unsafeEdges net ∪
        (safeSet net A).filter fun e => net.requester e ≠ none ∧ (outs net A e).card ≠ 2) := by
    intro e he
    obtain ⟨hb, hg⟩ := Finset.mem_filter.1 he
    have hsh : net.requester e ≠ none := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hA : e ∈ A
    · exact Or.inl ⟨hA, hsh⟩
    · by_cases hs : Safe net e
      · refine Or.inr (Or.inr ⟨(mem_safeSet net).2 ⟨hA, hs⟩, hsh, fun h2 => hg ?_⟩)
        exact Finset.mem_filter.2 ⟨(mem_safeSet net).2 ⟨hA, hs⟩, h2⟩
      · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (A.filter fun e => net.requester e ≠ none) (unsafeEdges net ∪
    (safeSet net A).filter fun e => net.requester e ≠ none ∧ (outs net A e).card ≠ 2)
  have h3 := Finset.card_union_le (unsafeEdges net)
    ((safeSet net A).filter fun e => net.requester e ≠ none ∧ (outs net A e).card ≠ 2)
  have h4 := notGood_card net A
  omega

/-- `|sgood| ≥ 2B - 2X`. -/
theorem sgood_card :
    2 * (branchBlocks net).card ≤ (sgood net A).card +
      2 * ((A.filter fun e => net.requester e ≠ none).card + (unsafeEdges net).card +
        (badRecv net A).card) := by
  classical
  have hbo := branchOut_card net
  have hng := branch_notGood_card net A
  set BO := branchOut net
  set X := (A.filter fun e => net.requester e ≠ none).card + (unsafeEdges net).card +
    (badRecv net A).card
  -- good edges of BO whose other output is good are sibling-good
  have hsib : (BO.filter fun e => e ∈ goodSet net A ∧ otherOut net e ∈ goodSet net A).card ≤
      (sgood net A).card := by
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨hb, hg, hog⟩ := Finset.mem_filter.1 he
    obtain ⟨hne, hs⟩ := otherOut_spec net (branch_other net hb)
    refine Finset.mem_filter.2 ⟨hg, le_antisymm (gd_card_le net A _) ?_⟩
    have : ({e, otherOut net e} : Finset E) ⊆ gd net A (net.source e) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hg, rfl⟩
      · exact Finset.mem_filter.2 ⟨hog, hs⟩
    have := Finset.card_le_card this
    rwa [Finset.card_pair (Ne.symm hne)] at this
  have hsplit := Finset.card_filter_add_card_filter_not (s := BO)
    (fun e => e ∈ goodSet net A ∧ otherOut net e ∈ goodSet net A)
  have hbad : (BO.filter fun e => ¬ (e ∈ goodSet net A ∧ otherOut net e ∈ goodSet net A)).card ≤
      2 * X := by
    have hsub : BO.filter (fun e => ¬ (e ∈ goodSet net A ∧ otherOut net e ∈ goodSet net A)) ⊆
        BO.filter (fun e => e ∉ goodSet net A) ∪
          BO.filter (fun e => otherOut net e ∉ goodSet net A) := by
      intro e he
      obtain ⟨hb, hn⟩ := Finset.mem_filter.1 he
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hg : e ∈ goodSet net A
      · exact Or.inr ⟨hb, fun h => hn ⟨hg, h⟩⟩
      · exact Or.inl ⟨hb, hg⟩
    have hinj : (BO.filter fun e => otherOut net e ∉ goodSet net A).card ≤
        (BO.filter fun e => e ∉ goodSet net A).card := by
      refine Finset.card_le_card_of_injOn (otherOut net) ?_ ?_
      · intro e he
        obtain ⟨hb, hn⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨branch_all_shared net hb (otherOut_spec net (branch_other net hb)).2,
          hn⟩
      · intro f1 hf1 f2 hf2 heq
        obtain ⟨h1, s1⟩ := otherOut_spec net (branch_other net (Finset.mem_filter.1 hf1).1)
        obtain ⟨h2, s2⟩ := otherOut_spec net (branch_other net (Finset.mem_filter.1 hf2).1)
        by_contra h12
        rw [heq] at h1 s1
        exact no_three net (otherOut net f2) f1 f2 h1 h2 h12 s1.symm s2.symm
    have := Finset.card_le_card hsub
    have := Finset.card_union_le (BO.filter fun e => e ∉ goodSet net A)
      (BO.filter fun e => otherOut net e ∉ goodSet net A)
    omega
  omega

end PoissonReserve.Paper1
