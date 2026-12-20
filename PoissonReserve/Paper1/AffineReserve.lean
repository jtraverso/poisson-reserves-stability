module

public import PoissonReserve.Paper1.SiblingReserve

/-!
# P3: the affine reserve of R038 (with R036–R037 returns)

`c = 3/25`, `K = 1008/14725`, `K₊ = 1488/14425`, `η = K₊ - K`, `K_sib = 2232/13825`,
`σ = K_sib - K₊ = 18600/319081`. For `49/50 ≤ h ≤ 1`, at every pinned set with a capacity there
is a reserve `v ≥ 0` with `M_A v ≤ 1_P` and

`Σ v ≥ (2+4c+2K₊-2σ)s + 8σB - (7+34c+23K+35η+47σ)Δ - (1+14c+9K+13η+17σ)a - (2-4c-2K₊-6σ)p`.
-/

@[expose] public section


set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
variable (net : RedirectionIncidence E B) (A : Finset E)

/-- R037–R038 constants. -/
def resK : ℝ := 1008 / 14725
def resKp : ℝ := 1488 / 14425
def resSig : ℝ := 18600 / 319081

theorem gd_two_paired {P : B} {e : E} (he : e ∈ gd net A P) (h2 : (gd net A P).card = 2) :
    (mates net (safeSet net A) e).Nonempty := by
  obtain ⟨-, -, hs⟩ := (mem_gd net A).1 he
  obtain ⟨g, hg, hge⟩ := Finset.exists_mem_ne (by omega : 1 < (gd net A P).card) e
  obtain ⟨hgT, -, hgs⟩ := (mem_gd net A).1 hg
  exact ⟨g, (mem_mates net).2 ⟨hgT, hge, hgs.trans hs.symm⟩⟩

theorem gd_single {P : B} {e : E} (he : e ∈ gd net A P) (h2 : (gd net A P).card ≠ 2) :
    gd net A P = {e} := by
  have hle := gd_card_le net A P
  have hpos : 0 < (gd net A P).card := Finset.card_pos.2 ⟨e, he⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (by omega : (gd net A P).card = 1)
  rw [hx] at he ⊢; rw [Finset.mem_singleton.1 he]

/-- The coefficient of a unit, split over its good edges. -/
theorem coef_eq {e : E} (he : e ∈ goodSet net A) :
    (1 + unitLam net A (3/25) (net.source e)) *
        (unitRho net A (3/25) (net.source e) / (1 - unitRho net A (3/25) (net.source e))) =
      resK + (if e ∈ pgood net A then resKp - resK else 0) +
        (if e ∈ sgood net A then resSig else 0) := by
  classical
  have hgd : e ∈ gd net A (net.source e) := Finset.mem_filter.2 ⟨he, rfl⟩
  unfold unitLam unitRho resK resKp resSig
  by_cases h2 : (gd net A (net.source e)).card = 2
  · have hm := gd_two_paired net A hgd h2
    have hp : e ∈ pgood net A := Finset.mem_filter.2 ⟨he, hm⟩
    have hs : e ∈ sgood net A := Finset.mem_filter.2 ⟨he, h2⟩
    simp only [h2, true_or, if_true, hp, hs]
    norm_num
  · have hs : e ∉ sgood net A := fun hs => h2 (Finset.mem_filter.1 hs).2
    have h1 := gd_single net A hgd h2
    have hpe : paired net A (net.source e) ↔ e ∈ pgood net A := by
      constructor
      · rintro ⟨x, hx, hm⟩
        rw [h1, Finset.mem_singleton] at hx
        exact Finset.mem_filter.2 ⟨he, hx ▸ hm⟩
      · intro hp; exact ⟨e, hgd, (Finset.mem_filter.1 hp).2⟩
    by_cases hp : e ∈ pgood net A
    · have := hpe.2 hp
      simp only [h2, false_or, this, if_true, if_false, hp, hs]
      norm_num
    · have : ¬ paired net A (net.source e) := fun h => hp (hpe.1 h)
      simp only [h2, false_or, this, if_false, hp, hs]
      norm_num

theorem timeX_ge (h : ℝ) (h0 : 49/50 ≤ h) : 3/25 ≤ timeX h / 2 := by
  unfold timeX
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ (by linarith)]
  nlinarith

/-- **R038 affine reserve.** -/
theorem sibling_reserve {h : ℝ} (h0 : 49/50 ≤ h) (h1 : h ≤ 1) (κ : ℝ) (hκ : 0 < κ)
    (hcap : Capacity (topologyArray net (blockMu false net) h) A κ) :
    ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix (topologyArray net (blockMu false net) h) A e f * v f) ≤
        privInd (privEdges net) e) ∧
      (2 + 4 * (3/25) + 2 * resKp - 2 * resSig) * (Fintype.card B : ℝ) +
        8 * resSig * (branchBlocks net).card -
        (7 + 34 * (3/25) + 23 * resK + 35 * (resKp - resK) + 47 * resSig) *
          (2 * (Fintype.card B : ℝ) - Fintype.card E) -
        (1 + 14 * (3/25) + 9 * resK + 13 * (resKp - resK) + 17 * resSig) * A.card -
        (2 - 4 * (3/25) - 2 * resKp - 6 * resSig) * (A ∩ privEdges net).card
        ≤ ∑ e ∈ Aᶜ, v e := by
  classical
  set c : ℝ := 3/25 with hcdef
  have hc0 : (0:ℝ) ≤ c := by norm_num
  have hh0 : (0:ℝ) ≤ h := by linarith
  obtain ⟨v, hv0, hvf, hvk⟩ := neumann_reserve_exists net hh0 h1 A (privEdges net) κ hκ hcap c hc0
    (timeX_ge h h0)
  refine ⟨v, hv0, hvf, ?_⟩
  have hU := groupUnits net A c hc0
  have hρ1 : ∀ P ∈ (Finset.univ : Finset B), unitRho net A c P < 1 := fun P _ => by
    unfold unitRho; split_ifs <;> norm_num
  have hret := returns_limit hU hc0 hρ1 (∑ e ∈ Aᶜ, v e) hvk
  -- split the unit sum over good edges
  have hsplit : ∑ P : B, (1 + unitLam net A c P) * (unitRho net A c P / (1 - unitRho net A c P)) *
        ∑ h ∈ unitOut net A P, resIter net A c 1 h =
      ∑ e ∈ goodSet net A, (resK + (if e ∈ pgood net A then resKp - resK else 0) +
        (if e ∈ sgood net A then resSig else 0)) * recvMass net A c e := by
    have : ∀ P : B, (1 + unitLam net A c P) * (unitRho net A c P / (1 - unitRho net A c P)) *
        ∑ h ∈ unitOut net A P, resIter net A c 1 h =
        ∑ e ∈ gd net A P, (1 + unitLam net A c (net.source e)) *
          (unitRho net A c (net.source e) / (1 - unitRho net A c (net.source e))) *
            recvMass net A c e := by
      intro P
      rw [sum_unitOut, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [((mem_gd net A).1 he).2.2, recvMass_eq]
    rw [Finset.sum_congr rfl fun P _ => this P]
    have hgd : ∀ P : B, gd net A P = (goodSet net A).filter (fun e => net.source e = P) :=
      fun P => by ext e; simp [gd]
    simp only [hgd]
    rw [Finset.sum_fiberwise (s := goodSet net A) (g := net.source)
      (f := fun e => (1 + unitLam net A c (net.source e)) *
          (unitRho net A c (net.source e) / (1 - unitRho net A c (net.source e))) *
            recvMass net A c e)]
    exact Finset.sum_congr rfl fun e he => by rw [coef_eq net A he]
  have hZ : ∑ e ∈ goodSet net A, (resK + (if e ∈ pgood net A then resKp - resK else 0) +
        (if e ∈ sgood net A then resSig else 0)) * recvMass net A c e =
      resK * ∑ e ∈ goodSet net A, recvMass net A c e +
        (resKp - resK) * ∑ e ∈ pgood net A, recvMass net A c e +
        resSig * ∑ e ∈ sgood net A, recvMass net A c e := by
    have e1 : ∑ e ∈ pgood net A, recvMass net A c e =
        ∑ e ∈ goodSet net A, if e ∈ pgood net A then recvMass net A c e else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp [pgood]
    have e2 : ∑ e ∈ sgood net A, recvMass net A c e =
        ∑ e ∈ goodSet net A, if e ∈ sgood net A then recvMass net A c e else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp [sgood]
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  -- mass bounds
  have hTsub : ∀ S : Finset E, S ⊆ goodSet net A → S ⊆ safeSet net A :=
    fun S hS => hS.trans (Finset.filter_subset _ _)
  have hshS : ∀ S : Finset E, S ⊆ goodSet net A → ∀ e ∈ S, net.requester e ≠ none :=
    fun S hS e he => good_shared net A (hS he)
  have hpg : pgood net A ⊆ goodSet net A := Finset.filter_subset _ _
  have hsg : sgood net A ⊆ goodSet net A := Finset.filter_subset _ _
  have Zg := recv_sub_ge net A c hc0 (goodSet net A) (hTsub _ subset_rfl) (hshS _ subset_rfl)
  have Zb := recv_sub_ge net A c hc0 (pgood net A) (hTsub _ hpg) (hshS _ hpg)
  have Zs := recv_sub_ge net A c hc0 (sgood net A) (hTsub _ hsg) (hshS _ hsg)
  have W0 := mass_one_bound net A c
  have W1 := mass_two_bound net A c hc0
  -- counts, cast to ℝ
  have k1 : (((safeSet net A).filter fun e => net.requester e ≠ none).card : ℝ) ≤
      (goodSet net A).card + (badRecv net A).card := by exact_mod_cast good_card net A
  have k2 : ((badRecv net A).card : ℝ) + Fintype.card E ≤
      2 * Fintype.card B + A.card + (unsafeEdges net).card := by
    exact_mod_cast badRecv_card net A
  have k3 : ((sharedEdges net).card : ℝ) + (A ∩ privEdges net).card ≤
      ((safeSet net A).filter fun e => net.requester e ≠ none).card + A.card +
        (unsafeEdges net).card := by exact_mod_cast shared_le_safe net A
  have k4 : ((goodSet net A).card : ℝ) ≤ (pgood net A).card + (soleOut net).card + A.card +
      (unsafeEdges net).card := by exact_mod_cast pgood_card net A
  have k5 : 2 * ((branchBlocks net).card : ℝ) ≤ (sgood net A).card +
      2 * (((A.filter fun e => net.requester e ≠ none).card : ℝ) + (unsafeEdges net).card +
        (badRecv net A).card) := by exact_mod_cast sgood_card net A
  have k6 : ((A ∩ privEdges net).card : ℝ) + (A.filter fun e => net.requester e ≠ none).card =
      A.card := by exact_mod_cast pinned_split net A
  have k7 : ((soleOut net).card : ℝ) + Fintype.card E ≤ 2 * Fintype.card B := by
    exact_mod_cast soleOut_card net
  have k8 : ((unsafeEdges net).card : ℝ) + 2 * Fintype.card E ≤ 4 * Fintype.card B := by
    exact_mod_cast unsafe_card net
  have k9 : ((privEdges net).card : ℝ) + (sharedEdges net).card = Fintype.card E := by
    exact_mod_cast priv_add_shared net
  have k10 : (Fintype.card E : ℝ) + (sharedEdges net).card ≤ 3 * Fintype.card B := by
    exact_mod_cast rank_add_shared_le net
  rw [hsplit, hZ] at hret
  rw [hcdef] at W1
  unfold resK resKp resSig at *
  linarith

end PoissonReserve.Paper1
