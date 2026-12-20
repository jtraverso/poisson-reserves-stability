module

public import PoissonReserve.Paper1.PriceBudget

/-!
# P3: explicit form of the local slack

The double sum of `blockSlack` splits over the free outputs `O` and free inputs `I` of the block.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

def freeOut (net : RedirectionIncidence E B) (A : Finset E) (b : B) : Finset E :=
  Aᶜ.filter fun e => net.source e = b
def freeIn (net : RedirectionIncidence E B) (A : Finset E) (b : B) : Finset E :=
  Aᶜ.filter fun e => net.requester e = some b

/-- Reverse extra of an output `e` and an input `f` of `b`. -/
def revExtra (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (θ : B → B → ℝ)
    (A : Finset E) (b : B) (e f : E) : ℝ :=
  if net.requester e = some (net.source f) then θ b (net.source f) *
    excOI (g (net.source f)) (pinOut net A (net.source f)) (pinIn net A (net.source f)) else 0

omit [Fintype B] in
theorem free_disjoint (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    Disjoint (freeOut net A b) (freeIn net A b) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  have a := (Finset.mem_filter.1 h1).2
  have c := (Finset.mem_filter.1 h2).2
  exact net.noLoop e (by rw [a]; exact c)

omit [Fintype B] in
theorem blockSlack_split (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (θ : B → B → ℝ)
    (pot : B → ℝ → ℝ) (P : B → ℝ) (A : Finset E) (y : E → ℝ) (b : B) :
    blockSlack net g θ pot P A y b =
      P b + (∑ e ∈ freeOut net A b, (y e ^ 2 - 2 * y e - outPotential net pot y e)) -
        excOO (g b) (pinOut net A b) (pinIn net A b) *
          (∑ e ∈ freeOut net A b, ∑ f ∈ (freeOut net A b).erase e, y e * y f) -
        2 * excOI (g b) (pinOut net A b) (pinIn net A b) *
          (∑ e ∈ freeOut net A b, ∑ f ∈ freeIn net A b, y e * y f * (1 + revExtra net g θ A b e f)) +
        defII (g b) (pinOut net A b) (pinIn net A b) *
          (∑ e ∈ freeIn net A b, ∑ f ∈ (freeIn net A b).erase e, y e * y f) +
        ∑ e ∈ freeIn net A b, pot b (y e) := by
  set O := freeOut net A b with hO
  set I := freeIn net A b with hI
  have hdis : Disjoint O I := free_disjoint net A b
  have mO : ∀ e ∈ O, net.source e = b := fun e h => (Finset.mem_filter.1 h).2
  have mI : ∀ e ∈ I, net.requester e = some b := fun e h => (Finset.mem_filter.1 h).2
  have nOI : ∀ e ∈ O, net.requester e ≠ some b := fun e h => by
    have := net.noLoop e; rwa [mO e h] at this
  have nIO : ∀ e ∈ I, net.source e ≠ b := fun e h h' => net.noLoop e (by rw [h']; exact mI e h)
  set G : E → E → ℝ := fun e f => y e * blockEntry net g θ A b e f * y f with hG
  have z1 : ∀ e ∈ Aᶜ, e ∉ O ∪ I → ∀ f, G e f = 0 := by
    intro e he hn f
    simp only [Finset.mem_union, not_or] at hn
    have h1 : net.source e ≠ b := fun h => hn.1 (Finset.mem_filter.2 ⟨he, h⟩)
    have h2 : net.requester e ≠ some b := fun h => hn.2 (Finset.mem_filter.2 ⟨he, h⟩)
    simp [hG, blockEntry_inactive net g θ A b e f h1 h2]
  have z2 : ∀ f ∈ Aᶜ, f ∉ O ∪ I → ∀ e, G e f = 0 := by
    intro f hf hn e
    have := z1 f hf hn e
    simp only [hG] at this ⊢
    rw [blockEntry_symm]; linarith
  have sub : O ∪ I ⊆ Aᶜ := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have s1 : (∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ.erase e, G e f) = ∑ e ∈ O ∪ I, ∑ f ∈ (O ∪ I).erase e, G e f := by
    rw [← Finset.sum_subset sub fun e he hn => Finset.sum_eq_zero fun f _ => z1 e he hn f]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine (Finset.sum_subset (Finset.erase_subset_erase e sub) fun f hf hn => ?_).symm
    refine z2 f (Finset.mem_of_mem_erase hf) (fun h => hn ?_) e
    exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hf, h⟩
  have eO : ∀ e ∈ O, (O ∪ I).erase e = O.erase e ∪ I := fun e he => by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hdis he)]
  have eI : ∀ e ∈ I, (O ∪ I).erase e = O ∪ I.erase e := fun e he => by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hdis he)]
  have s2 : (∑ e ∈ O ∪ I, ∑ f ∈ (O ∪ I).erase e, G e f) =
      (∑ e ∈ O, ∑ f ∈ O.erase e, G e f) + (∑ e ∈ O, ∑ f ∈ I, G e f) +
        ((∑ e ∈ I, ∑ f ∈ O, G e f) + ∑ e ∈ I, ∑ f ∈ I.erase e, G e f) := by
    rw [Finset.sum_union hdis, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [eO e he, Finset.sum_union (hdis.mono_left (Finset.erase_subset _ _))]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [eI e he, Finset.sum_union (hdis.mono_right (Finset.erase_subset _ _))]
  have s3 : (∑ e ∈ I, ∑ f ∈ O, G e f) = ∑ e ∈ O, ∑ f ∈ I, G e f := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    simp only [hG]; rw [blockEntry_symm]; ring
  have t1 : (∑ e ∈ O, ∑ f ∈ O.erase e, G e f) =
      -excOO (g b) (pinOut net A b) (pinIn net A b) * ∑ e ∈ O, ∑ f ∈ O.erase e, y e * y f := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
    simp only [hG, blockEntry, mO e he, mO f (Finset.mem_of_mem_erase hf), and_self, ite_true]
    ring
  have t2 : (∑ e ∈ O, ∑ f ∈ I, G e f) =
      -excOI (g b) (pinOut net A b) (pinIn net A b) *
        ∑ e ∈ O, ∑ f ∈ I, y e * y f * (1 + revExtra net g θ A b e f) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
    simp only [hG, blockEntry, revExtra, mO e he, nIO f hf, mI f hf, and_true, and_false,
      ite_true, ite_false]
    ring
  have t3 : (∑ e ∈ I, ∑ f ∈ I.erase e, G e f) =
      defII (g b) (pinOut net A b) (pinIn net A b) * ∑ e ∈ I, ∑ f ∈ I.erase e, y e * y f := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
    have hf' := Finset.mem_of_mem_erase hf
    simp only [hG, blockEntry, nIO e he, nIO f hf', mI e he, mI f hf', and_self, and_false,
      false_and, ite_true, ite_false]
    ring
  have t0 : blockSlack net g θ pot P A y b =
      P b + (∑ e ∈ O, (y e ^ 2 - 2 * y e - outPotential net pot y e)) +
        (∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ.erase e, G e f) + ∑ e ∈ I, pot b (y e) := rfl
  rw [t0, s1, s2, s3, t1, t2, t3]
  ring

/-! Counting -/

omit [Fintype B] in
theorem card_free_out (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    pinOut net A b + (freeOut net A b).card = (outgoingEdges net.source Finset.univ b).card := by
  unfold pinOut freeOut outgoingEdges
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e; by_cases h : e ∈ A <;> simp [h]
  · rw [Finset.disjoint_left]; intro e h1 h2; simp_all

omit [Fintype B] in
theorem card_free_in (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    pinIn net A b + (freeIn net A b).card = (incomingEdges net.requester Finset.univ b).card := by
  unfold pinIn freeIn incomingEdges
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e; by_cases h : e ∈ A <;> simp [h]
  · rw [Finset.disjoint_left]; intro e h1 h2; simp_all

/-- Shared free outputs. -/
def freeShared (net : RedirectionIncidence E B) (A : Finset E) (b : B) : ℕ :=
  ((freeOut net A b).filter fun e => net.requester e ≠ none).card

omit [Fintype B] in
theorem card_shared (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    pinShared net A b + freeShared net A b = (sharedOut net b).card := by
  unfold pinShared freeShared sharedOut freeOut
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e; by_cases h : e ∈ A <;> simp [h]
  · rw [Finset.disjoint_left]; intro e h1 h2; simp_all

omit [Fintype E] [Fintype B] in
theorem card_private (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    pinPrivate net A b + pinShared net A b = pinOut net A b := by
  unfold pinShared pinPrivate pinOut outgoingEdges
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e; by_cases h : net.requester e = none <;> simp [h]
  · rw [Finset.disjoint_left]; intro e h1 h2; simp_all

end PoissonReserve.Paper1
