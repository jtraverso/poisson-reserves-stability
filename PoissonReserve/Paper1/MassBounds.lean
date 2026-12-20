module

public import PoissonReserve.Paper1.ReserveCounts

/-!
# P3: mass of the first Neumann terms (R034 §2, R035 §2)

`T` is the unpinned safe set, `b` the indicator of the private edges, `v₀ = P⁻¹ b` and
`v₁ = P⁻¹ (b + N v₀)`. With `r`, `s`, `M`, `P₀ = r - M`, `Δ = 2s - r`, `a = |A|` and
`p = |A ∩ P|`:

* `W₀ = Σ v₀ ≥ 2P₀ - 3Δ - a - 2p` (`mass_one_bound`), hence `≥ 2s - 7Δ - a - 2p`;
* `W₁ = Σ v₁ ≥ W₀ + c (4M - 38Δ - 14a + 4p)` for `c ≥ 0` (`mass_two_bound`).

The columns of `P⁻¹` add to `2` on a paired safe output and to `1` on an unpaired one; the
second bound charges `c` for each safe shared edge to the `v₀` mass of its receiver's outputs.
-/

@[expose] public section


set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
variable (net : RedirectionIncidence E B)

/-- Indicator of an edge of `T` with no partner in `T`. -/
def unp (T : Finset E) (f : E) : ℝ := if ¬ (mates net T f).Nonempty then 1 else 0

theorem unp_nonneg (T : Finset E) (f : E) : 0 ≤ unp net T f := by
  unfold unp; split_ifs <;> norm_num

theorem unp_le_one (T : Finset E) (f : E) : unp net T f ≤ 1 := by
  unfold unp; split_ifs <;> norm_num

theorem pairPinv_symm (T : Finset E) (e f : E) : pairPinv net T e f = pairPinv net T f e := by
  unfold pairPinv
  by_cases h : e = f
  · subst h; rfl
  · by_cases hs : net.source e = net.source f
    · simp [h, Ne.symm h, hs]
    · simp [h, Ne.symm h, hs, Ne.symm hs]

/-- Column sums of `P⁻¹`: `2` on paired outputs, `1` on unpaired ones. -/
theorem colSum (T : Finset E) (f : E) (hf : f ∈ T) :
    ∑ e ∈ T, pairPinv net T e f = 2 - unp net T f := by
  have h1 : ∑ e ∈ T, pairPinv net T e f = ∑ e ∈ T, pairPinv net T f e * (fun _ => (1:ℝ)) e :=
    Finset.sum_congr rfl fun e _ => by rw [pairPinv_symm, mul_one]
  rw [h1, inner_eq net T _ f hf]
  unfold unp
  rcases mates_cases net T f with h | ⟨e', h⟩
  · rw [h]; norm_num
  · rw [h]; norm_num

theorem sum_tApp (T : Finset E) (y : E → ℝ) :
    ∑ e ∈ T, tApp T (pairPinv net T) y e = ∑ f ∈ T, (2 - unp net T f) * y f := by
  unfold tApp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [← Finset.sum_mul, colSum net T f hf]

/-- The Neumann iterates of the R035 reserve with private load. -/
def resIter (A : Finset E) (c : ℝ) (k : ℕ) : E → ℝ :=
  neumannIter (safeSet net A) (pairPinv net (safeSet net A)) (incN net c)
    (privInd (privEdges net)) k

section
variable (A : Finset E) (c : ℝ)

theorem resIter_one (e : E) (he : e ∈ safeSet net A) :
    resIter net A c 1 e =
      tApp (safeSet net A) (pairPinv net (safeSet net A)) (privInd (privEdges net)) e := by
  simp [resIter, neumannIter, he, tApp_zero]

theorem resIter_two (e : E) (he : e ∈ safeSet net A) :
    resIter net A c 2 e =
      tApp (safeSet net A) (pairPinv net (safeSet net A))
        (fun f => privInd (privEdges net) f +
          tApp (safeSet net A) (incN net c) (resIter net A c 1) f) e := by
  simp [resIter, neumannIter, he]

theorem mass_one_eq :
    ∑ e ∈ safeSet net A, resIter net A c 1 e =
      ∑ f ∈ safeSet net A, (2 - unp net (safeSet net A) f) * privInd (privEdges net) f := by
  rw [← sum_tApp]
  exact Finset.sum_congr rfl fun e he => resIter_one net A c e he

theorem mass_two_eq :
    ∑ e ∈ safeSet net A, resIter net A c 2 e =
      ∑ e ∈ safeSet net A, resIter net A c 1 e +
        ∑ f ∈ safeSet net A, (2 - unp net (safeSet net A) f) *
          tApp (safeSet net A) (incN net c) (resIter net A c 1) f := by
  rw [Finset.sum_congr rfl fun e he => resIter_two net A c e he, sum_tApp, mass_one_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- `W₀ ≥ 2 |T ∩ P| - #unpaired`. -/
theorem mass_one_ge :
    2 * (((safeSet net A) ∩ privEdges net).card : ℝ) -
      (((safeSet net A).filter fun f => ¬ (mates net (safeSet net A) f).Nonempty).card : ℝ) ≤
    ∑ e ∈ safeSet net A, resIter net A c 1 e := by
  rw [mass_one_eq]
  have h1 : ∀ f ∈ safeSet net A, 2 * privInd (privEdges net) f - unp net (safeSet net A) f ≤
      (2 - unp net (safeSet net A) f) * privInd (privEdges net) f := by
    intro f _; unfold privInd unp; split_ifs <;> norm_num
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h1)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold privInd unp
  rw [Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- **R034/R035**: `W₀ ≥ 2P₀ - 3Δ - a - 2p`. -/
theorem mass_one_bound :
    2 * ((privEdges net).card : ℝ) - 3 * (2 * Fintype.card B - Fintype.card E) - A.card -
      2 * (A ∩ privEdges net).card ≤ ∑ e ∈ safeSet net A, resIter net A c 1 e := by
  have h1 := mass_one_ge net A c
  have h2 : (((safeSet net A).filter fun f => ¬ (mates net (safeSet net A) f).Nonempty).card : ℝ)
      ≤ (soleOut net).card + A.card + (unsafeEdges net).card := by
    exact_mod_cast unpaired_card net A
  have h3 : ((soleOut net).card : ℝ) + Fintype.card E ≤ 2 * Fintype.card B := by
    exact_mod_cast soleOut_card net
  have h4 : ((unsafeEdges net).card : ℝ) + 2 * Fintype.card E ≤ 4 * Fintype.card B := by
    exact_mod_cast unsafe_card net
  have h5 : (((safeSet net A) ∩ privEdges net).card : ℝ) + (A ∩ privEdges net).card =
      (privEdges net).card := by
    exact_mod_cast safe_priv_card net A
  linarith

/-- `P₀ ≥ s - 2Δ`, so `W₀ ≥ 2s - 7Δ - a - 2p`. -/
theorem mass_one_bound' :
    2 * (Fintype.card B : ℝ) - 7 * (2 * Fintype.card B - Fintype.card E) - A.card -
      2 * (A ∩ privEdges net).card ≤ ∑ e ∈ safeSet net A, resIter net A c 1 e := by
  have h1 := mass_one_bound net A c
  have h2 : ((privEdges net).card : ℝ) + (sharedEdges net).card = Fintype.card E := by
    exact_mod_cast priv_add_shared net
  have h3 : (Fintype.card E : ℝ) + (sharedEdges net).card ≤ 3 * Fintype.card B := by
    exact_mod_cast rank_add_shared_le net
  linarith

theorem resIter_nonneg (hc : 0 ≤ c) (k : ℕ) (e : E) : 0 ≤ resIter net A c k e :=
  neumannIter_nonneg (neumannData_safe net A (privEdges net) c hc) k e

theorem resIter_one_le (e : E) : resIter net A c 1 e ≤ 2 := by
  by_cases he : e ∈ safeSet net A
  · rw [resIter_one net A c e he]
    unfold tApp
    rw [inner_eq net _ _ e he]
    have hb : ∀ f, 0 ≤ privInd (privEdges net) f ∧ privInd (privEdges net) f ≤ 1 := fun f => by
      unfold privInd; split_ifs <;> norm_num
    rcases mates_cases net (safeSet net A) e with h | ⟨e', h⟩
    · rw [h]; simp only [Finset.not_nonempty_empty, ite_false, Finset.sum_empty, add_zero]
      linarith [hb e]
    · rw [h]; simp only [Finset.singleton_nonempty, ite_true, Finset.sum_singleton]
      linarith [hb e, hb e']
  · simp [resIter, neumannIter_off _ _ he]

/-- `v₀` mass on the outputs of the receiver of `f`. -/
def recvMass (f : E) : ℝ :=
  ∑ g ∈ safeSet net A, if net.requester f = some (net.source g) then resIter net A c 1 g else 0

theorem recvMass_nonneg (hc : 0 ≤ c) (f : E) : 0 ≤ recvMass net A c f :=
  Finset.sum_nonneg fun g _ => by split_ifs; exacts [resIter_nonneg net A c hc 1 g, le_rfl]

theorem recvMass_le (f : E) : recvMass net A c f ≤ 4 := by
  unfold recvMass
  rcases hr : net.requester f with _ | b
  · simp
  · simp only [Option.some.injEq]
    rw [← Finset.sum_filter]
    have hcard : ((safeSet net A).filter fun g => b = net.source g).card ≤ 2 := by
      refine (Finset.card_le_card fun g hg => ?_).trans (block_out_le net b)
      simp only [outgoingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.1 hg).2.symm
    calc (∑ g ∈ (safeSet net A).filter fun g => b = net.source g, resIter net A c 1 g)
        ≤ ∑ _g ∈ (safeSet net A).filter fun g => b = net.source g, (2:ℝ) :=
          Finset.sum_le_sum fun g _ => resIter_one_le net A c g
      _ = 2 * (((safeSet net A).filter fun g => b = net.source g).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 4 := by
          have : (((safeSet net A).filter fun g => b = net.source g).card : ℝ) ≤ 2 := by
            exact_mod_cast hcard
          linarith

theorem incN_ge (hc : 0 ≤ c) (f : E) :
    c * recvMass net A c f ≤ tApp (safeSet net A) (incN net c) (resIter net A c 1) f := by
  unfold recvMass tApp
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have h0 := resIter_nonneg net A c hc 1 g
  have hcg := mul_nonneg hc h0
  by_cases hfg : f = g
  · subst hfg; simp [incN, net.noLoop f]
  · simp only [incN, hfg, ite_false]
    split_ifs <;> nlinarith

/-- `W₁ ≥ W₀ + c (2Z - 4 #unpaired)`, `Z` the receiver mass of the safe edges. -/
theorem mass_two_ge (hc : 0 ≤ c) :
    ∑ e ∈ safeSet net A, resIter net A c 1 e +
      c * (2 * ∑ f ∈ safeSet net A, recvMass net A c f -
        4 * (((safeSet net A).filter fun f => ¬ (mates net (safeSet net A) f).Nonempty).card : ℝ))
      ≤ ∑ e ∈ safeSet net A, resIter net A c 2 e := by
  rw [mass_two_eq]
  refine (add_le_add_iff_left _).2 ?_
  have hU : (((safeSet net A).filter fun f => ¬ (mates net (safeSet net A) f).Nonempty).card : ℝ)
      = ∑ f ∈ safeSet net A, unp net (safeSet net A) f := by
    unfold unp; rw [Finset.sum_boole]
  rw [hU, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have hu0 := unp_nonneg net (safeSet net A) f
  have hu1 := unp_le_one net (safeSet net A) f
  have hV0 := recvMass_nonneg net A c hc f
  have hV := recvMass_le net A c f
  have hN := incN_ge net A c hc f
  nlinarith [mul_nonneg (sub_nonneg.2 (show unp net (safeSet net A) f ≤ 2 by linarith))
      (sub_nonneg.2 hN), mul_nonneg (mul_nonneg hc hu0) (sub_nonneg.2 hV)]

open Classical in
/-- Blocks receiving some unpinned safe edge. -/
def goodRecv : Finset B :=
  Finset.univ.filter fun b => ∃ f ∈ safeSet net A, net.requester f = some b

theorem goodRecv_card :
    ((safeSet net A).filter fun e => net.requester e ≠ none).card ≤ (goodRecv net A).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun e => (net.requester e).getD (net.source e)) ?_ ?_
  · intro f hf
    obtain ⟨hT, hs⟩ := Finset.mem_filter.1 hf
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hs
    simp only [Finset.mem_coe, goodRecv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨f, hT, by rw [hb]; rfl⟩
  · intro f1 hf1 f2 hf2 heq
    obtain ⟨hT1, hs1⟩ := Finset.mem_filter.1 hf1
    obtain ⟨hT2, hs2⟩ := Finset.mem_filter.1 hf2
    obtain ⟨b1, hb1⟩ := Option.ne_none_iff_exists'.1 hs1
    obtain ⟨b2, hb2⟩ := Option.ne_none_iff_exists'.1 hs2
    simp only [hb1, hb2, Option.getD_some] at heq
    subst heq
    exact (((mem_safeSet net).1 hT1).2 f2 (by rw [hb1]; simp) (hb2.trans hb1.symm)).symm

/-- `Z ≥ W₀ - 4 (s - |T ∩ shared|)`. -/
theorem recv_total_ge (hc : 0 ≤ c) :
    ∑ e ∈ safeSet net A, resIter net A c 1 e -
      4 * ((Fintype.card B : ℝ) - ((safeSet net A).filter fun e => net.requester e ≠ none).card)
      ≤ ∑ f ∈ safeSet net A, recvMass net A c f := by
  classical
  set T := safeSet net A
  set G := goodRecv net A
  have hpt : ∀ g ∈ T, (if net.source g ∈ G then resIter net A c 1 g else 0) ≤
      ∑ f ∈ T, (if net.requester f = some (net.source g) then resIter net A c 1 g else 0) := by
    intro g _
    split_ifs with hg
    · obtain ⟨f, hf, hr⟩ := (Finset.mem_filter.1 hg).2
      refine le_trans (le_of_eq (by simp [hr]))
        (Finset.single_le_sum (f := fun f =>
          if net.requester f = some (net.source g) then resIter net A c 1 g else 0)
          (fun f _ => by split_ifs; exacts [resIter_nonneg net A c hc 1 g, le_rfl]) hf)
    · exact Finset.sum_nonneg fun f _ => by
        split_ifs; exacts [resIter_nonneg net A c hc 1 g, le_rfl]
  have hZ : ∑ f ∈ T, recvMass net A c f =
      ∑ g ∈ T, ∑ f ∈ T, (if net.requester f = some (net.source g) then resIter net A c 1 g
        else 0) := by
    unfold recvMass; exact Finset.sum_comm
  have hsplit : ∀ g ∈ T, resIter net A c 1 g =
      (if net.source g ∈ G then resIter net A c 1 g else 0) +
        (if net.source g ∉ G then resIter net A c 1 g else 0) := by
    intro g _; split_ifs <;> simp_all
  have hbad : ∑ g ∈ T, (if net.source g ∉ G then resIter net A c 1 g else 0) ≤
      4 * ((Fintype.card B : ℝ) - (T.filter fun e => net.requester e ≠ none).card) := by
    rw [← Finset.sum_filter]
    have hcard : (T.filter fun g => net.source g ∉ G).card ≤ 2 * (Gᶜ).card :=
      Finset.card_le_mul_card_image_of_maps_to
        (fun g hg => Finset.mem_compl.2 (Finset.mem_filter.1 hg).2) 2 fun b _ =>
          (Finset.card_le_card fun g hg => by
            simp only [outgoingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.1 hg).2).trans (block_out_le net b)
    have hG := goodRecv_card net A
    have hc' := Finset.card_compl G
    have hGs : G.card ≤ Fintype.card B := Finset.card_le_univ G
    have h1 : ((T.filter fun g => net.source g ∉ G).card : ℝ) ≤
        2 * ((Fintype.card B : ℝ) - (T.filter fun e => net.requester e ≠ none).card) := by
      have : ((T.filter fun g => net.source g ∉ G).card : ℝ) ≤ 2 * ((Gᶜ).card : ℝ) := by
        exact_mod_cast hcard
      rw [hc', Nat.cast_sub hGs] at this
      have hG' : ((T.filter fun e => net.requester e ≠ none).card : ℝ) ≤ G.card := by
        exact_mod_cast hG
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
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
  rw [hZ]
  have := Finset.sum_le_sum hpt
  linarith

/-- **R035**: `W₁ ≥ W₀ + c (4M - 38Δ - 14a + 4p)`. -/
theorem mass_two_bound (hc : 0 ≤ c) :
    ∑ e ∈ safeSet net A, resIter net A c 1 e +
      c * (4 * ((sharedEdges net).card : ℝ) - 38 * (2 * Fintype.card B - Fintype.card E) -
        14 * A.card + 4 * (A ∩ privEdges net).card)
      ≤ ∑ e ∈ safeSet net A, resIter net A c 2 e := by
  refine le_trans ?_ (mass_two_ge net A c hc)
  refine (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left ?_ hc)
  have h0 := mass_one_ge net A c
  have hZ := recv_total_ge net A c hc
  have h2 : (((safeSet net A).filter fun f => ¬ (mates net (safeSet net A) f).Nonempty).card : ℝ)
      ≤ (soleOut net).card + A.card + (unsafeEdges net).card := by
    exact_mod_cast unpaired_card net A
  have h3 : ((soleOut net).card : ℝ) + Fintype.card E ≤ 2 * Fintype.card B := by
    exact_mod_cast soleOut_card net
  have h4 : ((unsafeEdges net).card : ℝ) + 2 * Fintype.card E ≤ 4 * Fintype.card B := by
    exact_mod_cast unsafe_card net
  have h5 : (((safeSet net A) ∩ privEdges net).card : ℝ) + (A ∩ privEdges net).card =
      (privEdges net).card := by
    exact_mod_cast safe_priv_card net A
  have h6 : ((sharedEdges net).card : ℝ) + (A ∩ privEdges net).card ≤
      ((safeSet net A).filter fun e => net.requester e ≠ none).card + A.card +
        (unsafeEdges net).card := by
    exact_mod_cast shared_le_safe net A
  have h7 : ((privEdges net).card : ℝ) + (sharedEdges net).card = Fintype.card E := by
    exact_mod_cast priv_add_shared net
  linarith

end

section upper
variable (A : Finset E) (c : ℝ)

/-- `W₀ ≤ 2r ≤ 4s`. -/
theorem mass_one_le : ∑ e ∈ safeSet net A, resIter net A c 1 e ≤ 2 * Fintype.card E := by
  rw [mass_one_eq]
  calc _ ≤ ∑ _f ∈ safeSet net A, (2:ℝ) := Finset.sum_le_sum fun f _ => by
          have := unp_nonneg net (safeSet net A) f
          have := unp_le_one net (safeSet net A) f
          unfold privInd; split_ifs <;> nlinarith
    _ = 2 * ((safeSet net A).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 2 * Fintype.card E := by
          have : ((safeSet net A).card : ℝ) ≤ Fintype.card E := by
            exact_mod_cast Finset.card_le_univ _
          linarith

/-- A column of `N` on `T` adds to at most `3c`: one safe input, two outputs. -/
theorem incN_col (hc : 0 ≤ c) (g : E) : ∑ f ∈ safeSet net A, incN net c f g ≤ 3 * c := by
  have h1 : ((safeSet net A).filter fun f => net.requester f = some (net.source g)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f1 hf1 f2 hf2
    obtain ⟨hT1, r1⟩ := Finset.mem_filter.1 hf1
    obtain ⟨-, r2⟩ := Finset.mem_filter.1 hf2
    exact (((mem_safeSet net).1 hT1).2 f2 (by rw [r1]; simp) (r2.trans r1.symm)).symm
  have h2 : ((safeSet net A).filter fun f => net.requester g = some (net.source f)).card ≤ 2 := by
    rcases hr : net.requester g with _ | b
    · simp
    · refine (Finset.card_le_card fun f hf => ?_).trans (block_out_le net b)
      simp only [Finset.mem_filter, Option.some.injEq] at hf
      simp [outgoingEdges, hf.2.symm]
  calc ∑ f ∈ safeSet net A, incN net c f g
      ≤ ∑ f ∈ safeSet net A, c * ((if net.requester f = some (net.source g) then 1 else 0) +
          (if net.requester g = some (net.source f) then 1 else 0)) :=
        Finset.sum_le_sum fun f _ => by unfold incN; split_ifs <;> nlinarith
    _ = c * ((((safeSet net A).filter fun f => net.requester f = some (net.source g)).card : ℝ) +
          (((safeSet net A).filter fun f => net.requester g = some (net.source f)).card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    _ ≤ 3 * c := by
        have : (((safeSet net A).filter fun f => net.requester f = some (net.source g)).card : ℝ)
            ≤ 1 := by exact_mod_cast h1
        have : (((safeSet net A).filter fun f => net.requester g = some (net.source f)).card : ℝ)
            ≤ 2 := by exact_mod_cast h2
        nlinarith

/-- `W₁ ≤ (1 + 6c) W₀`. -/
theorem mass_two_le (hc : 0 ≤ c) :
    ∑ e ∈ safeSet net A, resIter net A c 2 e ≤
      (1 + 6 * c) * ∑ e ∈ safeSet net A, resIter net A c 1 e := by
  rw [mass_two_eq]
  have hd := neumannData_safe net A (privEdges net) c hc
  have hN0 : ∀ f ∈ safeSet net A,
      0 ≤ tApp (safeSet net A) (incN net c) (resIter net A c 1) f :=
    fun f hf => tApp_nonneg (hd.n_nonneg f hf) fun g _ => resIter_nonneg net A c hc 1 g
  have h1 : ∑ f ∈ safeSet net A, (2 - unp net (safeSet net A) f) *
        tApp (safeSet net A) (incN net c) (resIter net A c 1) f ≤
      2 * ∑ f ∈ safeSet net A, tApp (safeSet net A) (incN net c) (resIter net A c 1) f := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun f hf => by nlinarith [unp_nonneg net (safeSet net A) f, hN0 f hf]
  have h2 : ∑ f ∈ safeSet net A, tApp (safeSet net A) (incN net c) (resIter net A c 1) f ≤
      3 * c * ∑ g ∈ safeSet net A, resIter net A c 1 g := by
    unfold tApp
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (incN_col net A c hc g) (resIter_nonneg net A c hc 1 g)
  nlinarith

end upper

section signs
variable {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
include h0 h1

/-- Every truncated iterate is a feasible reserve for the topology tensor: `M_A v_k ≤ 1_P`. -/
theorem resIter_feasible (A : Finset E) (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ timeX h / 2) (k : ℕ) :
    ∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix (topologyArray net (blockMu false net) h) A e f *
      resIter net A c k f) ≤ privInd (privEdges net) e := by
  have hd := neumannData_safe net A (privEdges net) c hc0
  exact reserve_feasible (fun e he => Finset.mem_compl.2 ((mem_safeSet net).1 he).1)
    (fun e he f hf => condMatrix_le_pairP_sub net h0 h1 A c hc e f he hf)
    (fun e he heT f hf => condMatrix_le_zero net h0 h1 A e f (Finset.mem_compl.1 he)
      ((mem_safeSet net).1 hf).1 (fun hx => heT (hx ▸ hf)) ((mem_safeSet net).1 hf).2)
    (fun e _ => le_rfl) (fun e _ _ => by unfold privInd; split_ifs <;> norm_num)
    (neumannIter_nonneg hd k) (fun e he => neumannIter_off k e he)
    (fun e he => neumannIter_feasible hd k e he)

end signs

end PoissonReserve.Paper1
