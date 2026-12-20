module

public import PoissonReserve.TwoBlockInclusions


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

omit [Fintype E] [DecidableEq E] in
theorem two_block_requester_cases (net : RedirectionIncidence E B) (b₀ b₁ : B)
    (hB : (Finset.univ : Finset B) = {b₀,b₁}) (e : E) (hs : net.source e=b₀) :
    net.requester e=none ∨ net.requester e=some b₁ := by
  cases hr : net.requester e with
  | none => exact Or.inl rfl
  | some b =>
      have hb : b=b₀ ∨ b=b₁ := by simpa [hB] using (Finset.mem_univ b)
      rcases hb with rfl | rfl
      · exact (net.noLoop e (by simpa [hs] using hr)).elim
      · exact Or.inr rfl

theorem two_block_source_pair_has_private (net : RedirectionIncidence E B) (b₀ b₁ : B)
    (hB : (Finset.univ : Finset B) = {b₀,b₁})
    (hcap : (incomingEdges net.requester Finset.univ b₁).card ≤ 1)
    (x y : E) (hne : x≠y) (hx : net.source x=b₀) (hy : net.source y=b₀) :
    net.requester x=none ∨ net.requester y=none := by
  rcases two_block_requester_cases net b₀ b₁ hB x hx with hx0 | hx1
  · exact Or.inl hx0
  rcases two_block_requester_cases net b₀ b₁ hB y hy with hy0 | hy1
  · exact Or.inr hy0
  have hsub : ({x,y} : Finset E) ⊆ incomingEdges net.requester Finset.univ b₁ := by
    intro e he
    have he' : e=x ∨ e=y := by simpa using he
    rcases he' with rfl | rfl <;> simp [incomingEdges,hx1,hy1]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  omega

theorem two_block_full_outgoing (net : RedirectionIncidence E B)
    (hs : Fintype.card B=2) (hE : Fintype.card E=4) (b : B) :
    (outgoingEdges net.source Finset.univ b).card=2 ∧
    (incomingEdges net.requester Finset.univ b).card≤1 := by
  obtain ⟨b₀,b₁,hne,hB⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset B).card=2 by simpa using hs)
  have hc₀ := block_subset_capacities net (Finset.univ : Finset E) b₀
  have hc₁ := block_subset_capacities net (Finset.univ : Finset E) b₁
  have hout := outgoing_card_sum net (Finset.univ : Finset E)
  rw [hB,Finset.sum_pair hne,Finset.card_univ,hE] at hout
  have hb : b=b₀ ∨ b=b₁ := by simpa [hB] using (Finset.mem_univ b)
  rcases hb with rfl | rfl <;> omega

/-- Every two-block compatible support of size four has a private edge in each
source class. The other two edges can be shared or private. -/
theorem two_block_four_layout (net : RedirectionIncidence E B)
    (hs : Fintype.card B=2) (hE : Fintype.card E=4) :
    ∃ a b e f : E,
      a≠e ∧ b≠f ∧ net.source a≠net.source b ∧
      net.source e=net.source a ∧ net.source f=net.source b ∧
      net.requester a=none ∧ net.requester b=none ∧
      (Finset.univ : Finset E)={a,b,e,f} := by
  obtain ⟨b₀,b₁,hne,hB⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset B).card=2 by simpa using hs)
  have hc₀ := two_block_full_outgoing net hs hE b₀
  have hc₁ := two_block_full_outgoing net hs hE b₁
  obtain ⟨x₀,y₀,hxy₀,hpair₀⟩ := Finset.card_eq_two.mp hc₀.1
  obtain ⟨x₁,y₁,hxy₁,hpair₁⟩ := Finset.card_eq_two.mp hc₁.1
  have hx₀ : net.source x₀=b₀ := (Finset.mem_filter.mp (show x₀ ∈ outgoingEdges net.source Finset.univ b₀ by rw [hpair₀]; simp)).2
  have hy₀ : net.source y₀=b₀ := (Finset.mem_filter.mp (show y₀ ∈ outgoingEdges net.source Finset.univ b₀ by rw [hpair₀]; simp)).2
  have hx₁ : net.source x₁=b₁ := (Finset.mem_filter.mp (show x₁ ∈ outgoingEdges net.source Finset.univ b₁ by rw [hpair₁]; simp)).2
  have hy₁ : net.source y₁=b₁ := (Finset.mem_filter.mp (show y₁ ∈ outgoingEdges net.source Finset.univ b₁ by rw [hpair₁]; simp)).2
  have hp₀ := two_block_source_pair_has_private net b₀ b₁ hB hc₁.2 x₀ y₀ hxy₀ hx₀ hy₀
  have hp₁ := two_block_source_pair_has_private net b₁ b₀ (by simpa [Finset.pair_comm] using hB) hc₀.2 x₁ y₁ hxy₁ hx₁ hy₁
  have huniv : (Finset.univ : Finset E)={x₀,x₁,y₀,y₁} := by
    have hpart : (Finset.univ : Finset E)=outgoingEdges net.source Finset.univ b₀ ∪ outgoingEdges net.source Finset.univ b₁ := by
      ext e
      have hb : net.source e=b₀ ∨ net.source e=b₁ := by simpa [hB] using (Finset.mem_univ (net.source e))
      simpa [outgoingEdges] using hb
    rw [hpart,hpair₀,hpair₁]
    ext e
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rcases hp₀ with hp₀ | hp₀ <;> rcases hp₁ with hp₁ | hp₁
  · exact ⟨x₀,x₁,y₀,y₁,hxy₀,hxy₁,by simpa [hx₀,hx₁] using hne,
      hy₀.trans hx₀.symm,hy₁.trans hx₁.symm,hp₀,hp₁,huniv⟩
  · refine ⟨x₀,y₁,y₀,x₁,hxy₀,hxy₁.symm,by simpa [hx₀,hy₁] using hne,
      hy₀.trans hx₀.symm,hx₁.trans hy₁.symm,hp₀,hp₁,?_⟩
    rw [huniv]
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨y₀,x₁,x₀,y₁,hxy₀.symm,hxy₁,by simpa [hy₀,hx₁] using hne,
      hx₀.trans hy₀.symm,hy₁.trans hx₁.symm,hp₀,hp₁,?_⟩
    rw [huniv]
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨y₀,y₁,x₀,x₁,hxy₀.symm,hxy₁.symm,by simpa [hy₀,hy₁] using hne,
      hx₀.trans hy₀.symm,hx₁.trans hy₁.symm,hp₀,hp₁,?_⟩
    rw [huniv]
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

end PoissonReserve.R019
