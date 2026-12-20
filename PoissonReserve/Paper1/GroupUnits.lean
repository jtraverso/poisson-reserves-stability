module

public import PoissonReserve.Paper1.Returns

/-!
# P3: good receiver groups as return units (R036 §1, R037 §1, R038 §1)

A safe unpinned edge `e` is *good* if its receiver keeps both outputs in the safe set. Units are
indexed by the source block `P` of good edges:

* two good outputs (intact sibling parent): `ρ = 8c²`, `λ = 2c`;
* one good output, paired at its source: `ρ = (16/3)c²`, `λ = 2c`;
* one good output, unpaired: `ρ = 4c²`, `λ = c`.

`groupUnits` proves they form `ReturnUnits`.
-/

@[expose] public section


set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
variable (net : RedirectionIncidence E B) (A : Finset E) (c : ℝ)

/-- The safe unpinned outputs of `e`'s receiver. -/
def outs (e : E) : Finset E :=
  (safeSet net A).filter fun h => net.requester e = some (net.source h)

theorem mem_outs {e h : E} :
    h ∈ outs net A e ↔ h ∈ safeSet net A ∧ net.requester e = some (net.source h) := by
  simp [outs]

theorem outs_sub (e : E) : outs net A e ⊆ safeSet net A := Finset.filter_subset _ _

theorem recvMass_eq (e : E) : recvMass net A c e = ∑ h ∈ outs net A e, resIter net A c 1 h := by
  unfold recvMass outs; rw [Finset.sum_filter]

/-- Receivers of distinct safe edges are distinct. -/
theorem outs_inj {e e' h : E} (he : e ∈ safeSet net A) (h1 : h ∈ outs net A e)
    (h2 : h ∈ outs net A e') : e' = e := by
  have r1 := ((mem_outs net A).1 h1).2
  have r2 := ((mem_outs net A).1 h2).2
  exact ((mem_safeSet net).1 he).2 e' (by rw [r1]; simp) (r2.trans r1.symm)

theorem incN_nonneg (hc : 0 ≤ c) (e f : E) : 0 ≤ incN net c e f := by
  unfold incN; split_ifs <;> positivity

/-- `(N u)_e ≥ c · (mass of u on the outputs of e's receiver)`. -/
theorem tApp_incN_ge (hc : 0 ≤ c) {u : E → ℝ} (hu : ∀ e, 0 ≤ u e) (e : E) :
    c * ∑ h ∈ outs net A e, u h ≤ tApp (safeSet net A) (incN net c) u e := by
  unfold tApp
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun h hh => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (outs_sub net A e) fun h _ _ =>
      mul_nonneg (incN_nonneg net c hc e h) (hu h))
  have hr := ((mem_outs net A).1 hh).2
  have hne : e ≠ h := fun he => net.noLoop h (he ▸ hr)
  have := hu h
  simp only [incN, hne, hr, ite_false, ite_true]
  split_ifs <;> nlinarith

theorem incN_back (hc : 0 ≤ c) {e g : E} (hg : g ∈ outs net A e) : c ≤ incN net c g e := by
  have hr := ((mem_outs net A).1 hg).2
  have hne : g ≠ e := fun he => net.noLoop g (he ▸ hr)
  simp only [incN, hne, hr, ite_false, ite_true]
  split_ifs <;> linarith

/-- Inside a receiver with two safe outputs, the columns of `P⁻¹` add to `2`. -/
theorem colSum_outs {e h : E} (hh : h ∈ outs net A e) (h2 : (outs net A e).card = 2) :
    ∑ g ∈ outs net A e, pairPinv net (safeSet net A) g h = 2 := by
  have hT := ((mem_outs net A).1 hh).1
  have hsub : ∑ g ∈ outs net A e, pairPinv net (safeSet net A) g h =
      ∑ g ∈ safeSet net A, pairPinv net (safeSet net A) g h := by
    refine Finset.sum_subset (outs_sub net A e) fun g hgT hg => ?_
    have hne : g ≠ h := fun hx => hg (hx ▸ hh)
    have hs : net.source g ≠ net.source h := by
      intro hs
      exact hg ((mem_outs net A).2 ⟨hgT, by rw [hs]; exact ((mem_outs net A).1 hh).2⟩)
    simp [pairPinv, hne, hs]
  rw [hsub, colSum net _ h hT]
  have : unp net (safeSet net A) h = 0 := by
    obtain ⟨g, hg, hgh⟩ := Finset.exists_mem_ne (by omega : 1 < (outs net A e).card) h
    have hgT := ((mem_outs net A).1 hg).1
    have hs : net.source g = net.source h := by
      have r1 := ((mem_outs net A).1 hg).2
      have r2 := ((mem_outs net A).1 hh).2
      rw [r1] at r2; exact Option.some_injective _ r2
    unfold unp
    rw [ite_eq_right_iff]
    intro hn
    exact absurd ⟨g, (mem_mates net).2 ⟨hgT, hgh, hs⟩⟩ hn
  rw [this]; norm_num

/-- Two steps through a good receiver: `Σ_{outs e} D w ≥ 4c w_e`. -/
theorem outs_dOp_ge (hc : 0 ≤ c) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {e : E}
    (heT : e ∈ safeSet net A) (h2 : (outs net A e).card = 2) :
    4 * c * w e ≤ ∑ h ∈ outs net A e, dOp net A c w h := by
  have hd := neumannData_safe net A (privEdges net) c hc
  set y := fun g => tApp (safeSet net A) (incN net c) w g
  have hy0 : ∀ g ∈ safeSet net A, 0 ≤ y g := fun g hg =>
    tApp_nonneg (hd.n_nonneg g hg) fun f _ => hw f
  have h1 : ∀ h ∈ outs net A e,
      ∑ g ∈ outs net A e, pairPinv net (safeSet net A) h g * y g ≤ dOp net A c w h := by
    intro h hh
    have hT := ((mem_outs net A).1 hh).1
    simp only [dOp, hT, ite_true]
    exact Finset.sum_le_sum_of_subset_of_nonneg (outs_sub net A e) fun g hg _ =>
      mul_nonneg (hd.pinv_nonneg h hT g hg) (hy0 g hg)
  have h3 : ∀ g ∈ outs net A e, c * w e ≤ y g := by
    intro g hg
    have hgT := ((mem_outs net A).1 hg).1
    calc c * w e ≤ incN net c g e * w e :=
          mul_le_mul_of_nonneg_right (incN_back net A c hc hg) (hw e)
      _ ≤ y g := Finset.single_le_sum (f := fun f => incN net c g f * w f)
          (fun f _ => mul_nonneg (incN_nonneg net c hc g f) (hw f)) heT
  have hswap : ∑ h ∈ outs net A e, ∑ g ∈ outs net A e, pairPinv net (safeSet net A) h g * y g =
      ∑ g ∈ outs net A e, 2 * y g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← Finset.sum_mul, colSum_outs net A hg h2]
  have h4 : ∑ g ∈ outs net A e, 2 * (c * w e) ≤ ∑ g ∈ outs net A e, 2 * y g :=
    Finset.sum_le_sum fun g hg => by linarith [h3 g hg]
  rw [Finset.sum_const, h2] at h4
  calc 4 * c * w e = 2 • (2 * (c * w e)) := by rw [nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := h4
    _ = _ := hswap.symm
    _ ≤ _ := Finset.sum_le_sum h1

open Classical in
/-- Good edges: safe, unpinned, receiver with two safe unpinned outputs. -/
def goodSet : Finset E := (safeSet net A).filter fun e => (outs net A e).card = 2

open Classical in
/-- Good edges leaving the block `P`. -/
def gd (P : B) : Finset E := (goodSet net A).filter fun e => net.source e = P

theorem mem_gd {P : B} {e : E} :
    e ∈ gd net A P ↔ e ∈ safeSet net A ∧ (outs net A e).card = 2 ∧ net.source e = P := by
  classical
  simp [gd, goodSet, and_assoc]

open Classical in
def unitOut (P : B) : Finset E := (gd net A P).biUnion (outs net A)

open Classical in
def paired (P : B) : Prop := ∃ e ∈ gd net A P, (mates net (safeSet net A) e).Nonempty

open Classical in
def unitRho (P : B) : ℝ :=
  if (gd net A P).card = 2 then 8 * c ^ 2 else if paired net A P then 16 / 3 * c ^ 2 else 4 * c ^ 2

open Classical in
def unitLam (P : B) : ℝ := if (gd net A P).card = 2 ∨ paired net A P then 2 * c else c

theorem gd_card_le (P : B) : (gd net A P).card ≤ 2 :=
  (Finset.card_le_card fun e he => by
    simp only [outgoingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((mem_gd net A).1 he).2.2).trans (block_out_le net P)

theorem gd_outs_disj (P : B) : ((gd net A P : Set E)).PairwiseDisjoint (outs net A) := by
  intro e he e' he' hne
  refine Finset.disjoint_left.2 fun h h1 h2 => hne ?_
  exact (outs_inj net A ((mem_gd net A).1 he).1 h1 h2).symm

theorem sum_unitOut (P : B) (u : E → ℝ) :
    ∑ h ∈ unitOut net A P, u h = ∑ e ∈ gd net A P, ∑ h ∈ outs net A e, u h := by
  classical
  unfold unitOut
  exact Finset.sum_biUnion (gd_outs_disj net A P)

/-- `Σ_{e ∈ gd P} P⁻¹(e, e')` against the unit's `ρ`. -/
theorem unitRho_le (hc : 0 ≤ c) (P : B) {e' : E} (he' : e' ∈ gd net A P) :
    unitRho net A c P ≤ 4 * c ^ 2 * ∑ e ∈ gd net A P, pairPinv net (safeSet net A) e e' := by
  classical
  obtain ⟨hT', -, hs'⟩ := (mem_gd net A).1 he'
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hle := gd_card_le net A P
  have hpos : 0 < (gd net A P).card := Finset.card_pos.2 ⟨e', he'⟩
  unfold unitRho
  by_cases h2 : (gd net A P).card = 2
  · rw [if_pos h2]
    obtain ⟨g, hg, hge⟩ := Finset.exists_mem_ne (by omega : 1 < (gd net A P).card) e'
    obtain ⟨hgT, -, hgs⟩ := (mem_gd net A).1 hg
    have hpair : gd net A P = {e', g} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair (Ne.symm hge), h2]
    have hm : (mates net (safeSet net A) e').Nonempty :=
      ⟨g, (mem_mates net).2 ⟨hgT, hge, hgs.trans hs'.symm⟩⟩
    rw [hpair, Finset.sum_pair (Ne.symm hge)]
    have : net.source g = net.source e' := hgs.trans hs'.symm
    simp [pairPinv, hm, Ne.symm hge, hge, this]
    nlinarith
  · rw [if_neg h2]
    have h1 : gd net A P = {e'} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (by omega : (gd net A P).card = 1)
      rw [hx] at he' ⊢; rw [Finset.mem_singleton.1 he']
    rw [h1, Finset.sum_singleton]
    by_cases hp : paired net A P
    · rw [if_pos hp]
      obtain ⟨x, hx, hm⟩ := hp
      rw [h1, Finset.mem_singleton] at hx
      subst hx
      simp [pairPinv, hm]; nlinarith
    · rw [if_neg hp]
      have hm : ¬ (mates net (safeSet net A) e').Nonempty := fun hm =>
        hp ⟨e', by rw [h1]; exact Finset.mem_singleton_self _, hm⟩
      simp [pairPinv, hm]

theorem unitLam_le (hc : 0 ≤ c) (P : B) {e : E} (he : e ∈ gd net A P) :
    unitLam net A c P ≤ (2 - unp net (safeSet net A) e) * c := by
  classical
  obtain ⟨hT, -, hs⟩ := (mem_gd net A).1 he
  have hu1 := unp_le_one net (safeSet net A) e
  unfold unitLam
  split_ifs with h
  · have hm : (mates net (safeSet net A) e).Nonempty := by
      rcases h with h2 | ⟨x, hx, hm⟩
      · obtain ⟨g, hg, hge⟩ := Finset.exists_mem_ne (by omega : 1 < (gd net A P).card) e
        obtain ⟨hgT, -, hgs⟩ := (mem_gd net A).1 hg
        exact ⟨g, (mem_mates net).2 ⟨hgT, hge, hgs.trans hs.symm⟩⟩
      · by_cases hxe : x = e
        · exact hxe ▸ hm
        · obtain ⟨hxT, -, hxs⟩ := (mem_gd net A).1 hx
          exact ⟨x, (mem_mates net).2 ⟨hxT, hxe, hxs.trans hs.symm⟩⟩
    have : unp net (safeSet net A) e = 0 := by unfold unp; simp [hm]
    rw [this]; linarith
  · nlinarith

/-- **The good groups form return units.** -/
theorem groupUnits (hc : 0 ≤ c) :
    ReturnUnits net A c Finset.univ (unitOut net A) (gd net A) (unitRho net A c)
      (unitLam net A c) := by
  classical
  have hd := neumannData_safe net A (privEdges net) c hc
  refine
    { out_sub := fun P _ => Finset.biUnion_subset.2 fun e _ => outs_sub net A e
      in_sub := fun P _ e he => ((mem_gd net A).1 he).1
      out_disj := ?_
      in_disj := ?_
      rho_nonneg := fun P _ => by unfold unitRho; split_ifs <;> positivity
      lam_nonneg := fun P _ => by unfold unitLam; split_ifs <;> linarith
      ret := ?_
      odd := ?_ }
  · intro P _ P' _ hPP'
    refine Finset.disjoint_left.2 fun h h1 h2 => hPP' ?_
    obtain ⟨e, he, hh⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨e', he', hh'⟩ := Finset.mem_biUnion.1 h2
    have := outs_inj net A ((mem_gd net A).1 he).1 hh hh'
    rw [← ((mem_gd net A).1 he).2.2, ← ((mem_gd net A).1 he').2.2, this]
  · intro P _ P' _ hPP'
    refine Finset.disjoint_left.2 fun e h1 h2 => hPP' ?_
    rw [← ((mem_gd net A).1 h1).2.2, ← ((mem_gd net A).1 h2).2.2]
  · intro P _ u hu
    have hDu := dOp_nonneg net A c hc hu
    rw [sum_unitOut, sum_unitOut]
    -- two steps through each good edge
    have s1 : ∑ e ∈ gd net A P, 4 * c * dOp net A c u e ≤
        ∑ e ∈ gd net A P, ∑ h ∈ outs net A e, dOp net A c (dOp net A c u) h :=
      Finset.sum_le_sum fun e he =>
        outs_dOp_ge net A c hc hDu ((mem_gd net A).1 he).1 ((mem_gd net A).1 he).2.1
    -- one step into the good edges
    have s2 : ∀ e ∈ gd net A P, ∑ e' ∈ gd net A P, pairPinv net (safeSet net A) e e' *
        (c * ∑ h ∈ outs net A e', u h) ≤ dOp net A c u e := by
      intro e he
      have heT := ((mem_gd net A).1 he).1
      simp only [dOp, heT, ite_true]
      unfold tApp
      refine le_trans (Finset.sum_le_sum fun e' he' => mul_le_mul_of_nonneg_left
        (tApp_incN_ge net A c hc hu e') (hd.pinv_nonneg e heT e' ((mem_gd net A).1 he').1)) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ((mem_gd net A).1 hx).1)
        fun g hg _ => mul_nonneg (hd.pinv_nonneg e heT g hg)
          (tApp_nonneg (hd.n_nonneg g hg) fun f _ => hu f)
    have s3 : ∑ e ∈ gd net A P, 4 * c * ∑ e' ∈ gd net A P, pairPinv net (safeSet net A) e e' *
        (c * ∑ h ∈ outs net A e', u h) ≤ ∑ e ∈ gd net A P, 4 * c * dOp net A c u e :=
      Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (s2 e he) (by positivity)
    have s4 : ∑ e ∈ gd net A P, 4 * c * ∑ e' ∈ gd net A P, pairPinv net (safeSet net A) e e' *
        (c * ∑ h ∈ outs net A e', u h) =
        ∑ e' ∈ gd net A P, (4 * c ^ 2 * ∑ e ∈ gd net A P, pairPinv net (safeSet net A) e e') *
          ∑ h ∈ outs net A e', u h := by
      calc ∑ e ∈ gd net A P, 4 * c * ∑ e' ∈ gd net A P, pairPinv net (safeSet net A) e e' *
            (c * ∑ h ∈ outs net A e', u h)
          = ∑ e ∈ gd net A P, ∑ e' ∈ gd net A P, (4 * c ^ 2 * pairPinv net (safeSet net A) e e') *
              ∑ h ∈ outs net A e', u h :=
            Finset.sum_congr rfl fun e _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e' _ => by ring
        _ = ∑ e' ∈ gd net A P, ∑ e ∈ gd net A P, (4 * c ^ 2 * pairPinv net (safeSet net A) e e') *
              ∑ h ∈ outs net A e', u h := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun e' _ => by rw [← Finset.sum_mul, ← Finset.mul_sum]
    have s5 : unitRho net A c P * ∑ e' ∈ gd net A P, ∑ h ∈ outs net A e', u h ≤
        ∑ e' ∈ gd net A P, (4 * c ^ 2 * ∑ e ∈ gd net A P, pairPinv net (safeSet net A) e e') *
          ∑ h ∈ outs net A e', u h := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e' he' => mul_le_mul_of_nonneg_right
        (unitRho_le net A c hc P he') (Finset.sum_nonneg fun h _ => hu h)
    linarith
  · intro P _ w hw
    rw [sum_unitOut, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have h1 := unitLam_le net A c hc P he
    have h2 := tApp_incN_ge net A c hc hw e
    have h3 : 0 ≤ ∑ h ∈ outs net A e, w h := Finset.sum_nonneg fun h _ => hw h
    have hu1 := unp_le_one net (safeSet net A) e
    calc unitLam net A c P * ∑ h ∈ outs net A e, w h
        ≤ (2 - unp net (safeSet net A) e) * c * ∑ h ∈ outs net A e, w h :=
          mul_le_mul_of_nonneg_right h1 h3
      _ = (2 - unp net (safeSet net A) e) * (c * ∑ h ∈ outs net A e, w h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)

end PoissonReserve.Paper1
