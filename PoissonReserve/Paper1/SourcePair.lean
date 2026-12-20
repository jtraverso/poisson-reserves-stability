module

public import PoissonReserve.Paper1.SafeSigns

/-!
# P3: the R035 matrices on the safe set

On the unpinned safe set `T`, `P` is the source-pair matrix (`1` on the diagonal, `-1/2` between
the two outputs of a block), with the explicit nonnegative inverse (`1` for a single output,
`4/3` and `2/3` for a pair), and `N` puts `c` on each OI incidence between two edges.
For the topology tensor with `c ≤ x/2`: `M_A ≤ P - N` on `T` and `M_A ≤ 0` from outside `T`
into `T`. Hence (`neumann_reserve_exists`) every capacity at `A` yields a feasible reserve whose
mass dominates every Neumann iterate.
-/

@[expose] public section


set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
variable (net : RedirectionIncidence E B)

/-- The other outputs of `e`'s block inside `T`. -/
def mates (T : Finset E) (e : E) : Finset E :=
  T.filter fun g => g ≠ e ∧ net.source g = net.source e

def pairP (e f : E) : ℝ := if e = f then 1 else if net.source e = net.source f then -1/2 else 0

def pairPinv (T : Finset E) (e f : E) : ℝ :=
  if e = f then (if (mates net T e).Nonempty then 4/3 else 1)
  else if net.source e = net.source f then 2/3 else 0

def incN (c : ℝ) (e f : E) : ℝ :=
  if e = f then 0 else c * ((if net.requester e = some (net.source f) then 1 else 0) +
    (if net.requester f = some (net.source e) then 1 else 0))

theorem no_three (e f g : E) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (h1 : net.source f = net.source e) (h2 : net.source g = net.source e) : False := by
  have hb := block_out_le net (net.source e)
  have hsub : ({e, f, g} : Finset E) ⊆ outgoingEdges net.source Finset.univ (net.source e) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [outgoingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hef, heg]),
    Finset.card_insert_of_notMem (by simp [hfg]), Finset.card_singleton] at this
  omega

theorem mates_card_le (T : Finset E) (e : E) : (mates net T e).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro f hf g hg
  simp only [mates, Finset.mem_filter] at hf hg
  by_contra hfg
  exact no_three net e f g (Ne.symm hf.2.1) (Ne.symm hg.2.1) hfg hf.2.2 hg.2.2

theorem mates_cases (T : Finset E) (e : E) :
    mates net T e = ∅ ∨ ∃ e', mates net T e = {e'} := by
  rcases (mates net T e).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.card_eq_one.1 (le_antisymm (mates_card_le net T e) h.card_pos))

theorem mem_mates {T : Finset E} {e g : E} :
    g ∈ mates net T e ↔ g ∈ T ∧ g ≠ e ∧ net.source g = net.source e := by
  simp [mates]

/-- A sum over `T` of a function supported on `e` and its mates. -/
theorem sum_mates (T : Finset E) (e : E) (he : e ∈ T) (F : E → ℝ)
    (hF : ∀ f ∈ T, f ≠ e → net.source f ≠ net.source e → F f = 0) :
    ∑ f ∈ T, F f = F e + ∑ f ∈ mates net T e, F f := by
  have hsub : insert e (mates net T e) ⊆ T := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact he
    · exact ((mem_mates net).1 hf).1
  rw [← Finset.sum_insert (fun h => ((mem_mates net).1 h).2.1 rfl)]
  refine (Finset.sum_subset hsub fun f hfT hf => ?_).symm
  have h1 : f ≠ e := fun h => hf (by rw [h]; exact Finset.mem_insert_self _ _)
  refine hF f hfT h1 fun h2 => hf (Finset.mem_insert_of_mem ((mem_mates net).2 ⟨hfT, h1, h2⟩))

theorem inner_eq (T : Finset E) (x : E → ℝ) (f : E) (hf : f ∈ T) :
    (∑ g ∈ T, pairPinv net T f g * x g) =
      (if (mates net T f).Nonempty then 4/3 else 1) * x f +
        ∑ g ∈ mates net T f, 2/3 * x g := by
  rw [sum_mates net T f hf _ fun g _ h1 h2 => by
    simp [pairPinv, Ne.symm h1, Ne.symm h2]]
  congr 1
  · simp [pairPinv]
  · refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨-, h1, h2⟩ := (mem_mates net).1 hg
    simp [pairPinv, Ne.symm h1, h2.symm]

theorem pairP_inverse (T : Finset E) (x : E → ℝ) (e : E) (he : e ∈ T) :
    tApp T (pairP net) (fun f => tApp T (pairPinv net T) x f) e = x e := by
  unfold tApp
  rw [sum_mates net T e he _ fun f _ h1 h2 => by simp [pairP, Ne.symm h1, Ne.symm h2]]
  rcases mates_cases net T e with h | ⟨e', h⟩
  · rw [h, Finset.sum_empty, add_zero]
    beta_reduce
    rw [inner_eq net T x e he, h]
    simp [pairP]
  · obtain ⟨he'T, he'e, hs⟩ := (mem_mates net).1 (by rw [h]; exact Finset.mem_singleton_self e')
    have h' : mates net T e' = {e} := by
      rcases mates_cases net T e' with h0 | ⟨e'', h''⟩
      · exfalso
        have : e ∈ mates net T e' := (mem_mates net).2 ⟨he, Ne.symm he'e, hs.symm⟩
        rw [h0] at this; simp at this
      · have : e ∈ mates net T e' := (mem_mates net).2 ⟨he, Ne.symm he'e, hs.symm⟩
        rw [h''] at this ⊢; rw [Finset.mem_singleton.1 this]
    rw [h, Finset.sum_singleton]
    beta_reduce
    rw [inner_eq net T x e he, inner_eq net T x e' he'T, h, h']
    simp [pairP, Ne.symm he'e, hs.symm]
    ring

/-- The R035 Neumann data on the safe set. -/
theorem neumannData_safe (A Pr : Finset E) (c : ℝ) (hc : 0 ≤ c) :
    NeumannData (safeSet net A) (pairP net) (pairPinv net (safeSet net A)) (incN net c)
      (privInd Pr) where
  pinv_nonneg e _ f _ := by unfold pairPinv; split_ifs <;> norm_num
  n_nonneg e _ f _ := by unfold incN; split_ifs <;> positivity
  b_nonneg e _ := by unfold privInd; split_ifs <;> norm_num
  inv x e he := pairP_inverse net _ x e he

section signs
variable {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
include h0 h1

theorem condMatrix_le_pairP_sub (A : Finset E) (c : ℝ) (hc : c ≤ timeX h / 2) (e f : E)
    (he : e ∈ safeSet net A) (hf : f ∈ safeSet net A) :
    condMatrix (topologyArray net (blockMu false net) h) A e f ≤ pairP net e f - incN net c e f := by
  obtain ⟨heA, hse⟩ := (mem_safeSet net).1 he
  obtain ⟨hfA, hsf⟩ := (mem_safeSet net).1 hf
  by_cases hef : e = f
  · subst hef; simp [condMatrix, pairP, incN]
  · by_cases hs : net.source e = net.source f
    · have h2 := condMatrix_same_source (o := false) net h0 h1 A e f heA hfA hef hsf hs.symm
      have r1 : net.requester e ≠ some (net.source f) := by rw [← hs]; exact net.noLoop e
      have r2 : net.requester f ≠ some (net.source e) := by rw [hs]; exact net.noLoop f
      simp only [pairP, incN, hef, hs, r1, r2, net.noLoop f, ite_false, ite_true, add_zero, mul_zero]
      linarith
    · have h2 := condMatrix_cross (o := false) net h0 h1 A e f heA hfA hef hse hsf (Ne.symm hs) c hc
      simp only [pairP, incN, hef, hs, ite_false]
      linarith

/-- **The Neumann reserve exists** at every pinned set with a capacity. -/
theorem neumann_reserve_exists (A Pr : Finset E) (κ : ℝ) (hκ : 0 < κ)
    (hcap : Capacity (topologyArray net (blockMu false net) h) A κ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : c ≤ timeX h / 2) :
    ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix (topologyArray net (blockMu false net) h) A e f * v f) ≤
        privInd Pr e) ∧
      (∀ k, ∑ e ∈ safeSet net A,
        neumannIter (safeSet net A) (pairPinv net (safeSet net A)) (incN net c) (privInd Pr) k e
          ≤ ∑ e ∈ Aᶜ, v e) := by
  refine reserve_of_neumann _ A κ hκ hcap Pr (safeSet net A)
    (fun e he => Finset.mem_compl.2 ((mem_safeSet net).1 he).1) (pairP net) _ (incN net c)
    (neumannData_safe net A Pr c hc0)
    (fun e he f hf => condMatrix_le_pairP_sub net h0 h1 A c hc e f he hf)
    (fun e he heT f hf => ?_)
  have hef : e ≠ f := fun h => heT (h ▸ hf)
  exact condMatrix_le_zero net h0 h1 A e f (Finset.mem_compl.1 he)
    ((mem_safeSet net).1 hf).1 hef ((mem_safeSet net).1 hf).2

end signs

end PoissonReserve.Paper1
