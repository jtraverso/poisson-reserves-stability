module

public import PoissonReserve.Paper1.TwoBlockExactLayouts
public import PoissonReserve.Paper1.TwoBlockExactPairs
public import PoissonReserve.Paper1.TwoSevenLayout
public import PoissonReserve.PhysicalCardinality

@[expose] public section

/-! The physical rows and pins of a rank-four support in an eight-vertex bank. -/

noncomputable section
namespace PoissonReserve.Paper1
open R019

variable {E B R V : Type*} [Fintype E] [Fintype B] [Fintype R] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

set_option linter.unusedSectionVars false

private def blockRows (net : CompletePhysicalIncidence E B R) (b : B) : Finset R :=
  Finset.univ.image (fun i => net.row (blockRowEdge net b i))

private theorem blockRows_card (net : CompletePhysicalIncidence E B R) (b : B) :
    (blockRows net b).card = 3 := by
  unfold blockRows
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hi := blockRowEdge_spec net b i
    have hj := blockRowEdge_spec net b j
    have h := (net.rowSlot b _ _ (Or.inl hi.1) (Or.inl hj.1)).mpr hij
    simpa only [hi.2.1, hj.2.1] using h

private theorem private_row_not_mem (net : CompletePhysicalIncidence E B R) {x : E} {b : B}
    (hb : net.source x ≠ b) (hx : net.requester x = none) : net.row x ∉ blockRows net b := by
  intro hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  have hs := (blockRowEdge_spec net b i).1
  have hr := net.otherRequester x (blockRowEdge net b i) hi.symm (by rwa [hs])
  simp [hx] at hr

private theorem rank_four_row_set (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 2) (hV : Fintype.card V = 8)
    (S : Finset E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) S)
    (h4 : S.card = 4) : S.image net.row = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have hv := embedded_vertex_count emb
  rw [hB, hV] at hv
  rw [Finset.card_image_of_injOn]
  · simpa only [Finset.card_univ, h4] using (show Fintype.card R ≤ 4 by omega)
  · intro x hx y hy hxy
    exact congrArg Subtype.val (compatible_row_injective net.toPhysicalIncidence S hS
      (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

/-- The non-private edge of a block in a rank-four support requests the other block. -/
theorem rank_four_requester (net : CompletePhysicalIncidence E B R)
    (emb : PhysicalVertexEmbedding B R V) (hB : Fintype.card B = 2) (hV : Fintype.card V = 8)
    (u e v f : E) (hS : compatibleSet (physicalCompatible net.toPhysicalIncidence) {u, e, v, f})
    (h4 : ({u, e, v, f} : Finset E).card = 4) (hue : net.source e = net.source u)
    (huv : net.source u ≠ net.source v) (hru : net.requester u = none) :
    net.requester e = some (net.source v) := by
  cases hr : net.requester e with
  | none =>
    exfalso
    have hrows := rank_four_row_set net emb hB hV {u, e, v, f} hS h4
    have hu := private_row_not_mem net huv hru
    have he := private_row_not_mem net (hue ▸ huv) hr
    have hsub : blockRows net (net.source v) ⊆ {net.row v, net.row f} := by
      intro r hr'
      have hm : r ∈ ({u, e, v, f} : Finset E).image net.row := by rw [hrows]; simp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact (hu hr').elim
      · exact (he hr').elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [blockRows_card] at hle
    omega
  | some b =>
    have heb : net.source e ≠ b := by
      intro h
      exact net.noLoop e (hr.trans (congrArg some h.symm))
    exact congrArg some (two_block_third hB _ _ _ heb (hue ▸ huv))

/-- In a complete block, the edge in a given column on an incident row. -/
def edgeOnRow (net : CompletePhysicalIncidence E B R) (b : B) (x : E) (c : Fin 2) : E :=
  Classical.choose (net.complete b (net.slot b x) c)

theorem edgeOnRow_spec (net : CompletePhysicalIncidence E B R) (b : B) (x : E) (c : Fin 2)
    (hx : net.source x = b ∨ net.requester x = some b) :
    net.source (edgeOnRow net b x c) = b ∧ net.column (edgeOnRow net b x c) = c ∧
      net.row (edgeOnRow net b x c) = net.row x := by
  have h := Classical.choose_spec (net.complete b (net.slot b x) c)
  exact ⟨h.1, h.2.2, (net.rowSlot b _ _ (Or.inl h.1) hx).mp h.2.1⟩

theorem pinSet_eq_rows (net : CompletePhysicalIncidence E B R) (x y z : E)
    (hy : net.source y = net.source x ∨ net.requester y = some (net.source x))
    (hz : net.source z = net.source x ∨ net.requester z = some (net.source x))
    (hxy : net.row x ≠ net.row y) (hxz : net.row x ≠ net.row z) (hyz : net.row y ≠ net.row z)
    (c : Fin 2) (hc : c ≠ net.column x) :
    pinSet net x = {edgeOnRow net (net.source x) x c, edgeOnRow net (net.source x) y c,
      edgeOnRow net (net.source x) z c} := by
  have ex := edgeOnRow_spec net (net.source x) x c (Or.inl rfl)
  have ey := edgeOnRow_spec net (net.source x) y c hy
  have ez := edgeOnRow_spec net (net.source x) z c hz
  ext g
  simp only [pinSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hcol⟩
    have hgc : net.column g = c := by
      revert hcol hc
      generalize net.column g = g'
      generalize net.column x = x'
      intro hg hx
      fin_cases g' <;> fin_cases x' <;> fin_cases c <;> simp_all
    have hsxy : net.slot (net.source x) x ≠ net.slot (net.source x) y :=
      fun h => hxy ((net.rowSlot _ _ _ (Or.inl rfl) hy).mp h)
    have hsxz : net.slot (net.source x) x ≠ net.slot (net.source x) z :=
      fun h => hxz ((net.rowSlot _ _ _ (Or.inl rfl) hz).mp h)
    have hsyz : net.slot (net.source x) y ≠ net.slot (net.source x) z :=
      fun h => hyz ((net.rowSlot _ _ _ hy hz).mp h)
    have hg : net.slot (net.source x) g = net.slot (net.source x) x ∨
        net.slot (net.source x) g = net.slot (net.source x) y ∨
        net.slot (net.source x) g = net.slot (net.source x) z := by
      omega
    rcases hg with hg | hg | hg
    · exact Or.inl (net.edge_ext g _ (hs.trans ex.1.symm) (hgc.trans ex.2.1.symm)
        (((net.rowSlot _ _ _ (Or.inl hs) (Or.inl rfl)).mp hg).trans ex.2.2.symm))
    · exact Or.inr (Or.inl (net.edge_ext g _ (hs.trans ey.1.symm) (hgc.trans ey.2.1.symm)
        (((net.rowSlot _ _ _ (Or.inl hs) hy).mp hg).trans ey.2.2.symm)))
    · exact Or.inr (Or.inr (net.edge_ext g _ (hs.trans ez.1.symm) (hgc.trans ez.2.1.symm)
        (((net.rowSlot _ _ _ (Or.inl hs) hz).mp hg).trans ez.2.2.symm)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨ex.1, ex.2.1.symm ▸ hc⟩
    · exact ⟨ey.1, ey.2.1.symm ▸ hc⟩
    · exact ⟨ez.1, ez.2.1.symm ▸ hc⟩

theorem retained_other_request_impossible (net : CompletePhysicalIncidence E B R)
    (θ : MarkedAuxiliary B R) (g x : E) (hr : net.row g = net.row x)
    (hs : net.source g ≠ net.source x) (hcan : physicalCanonical net θ.1 g)
    (hret : physicalRescueRequirement net θ g = .retained) :
    physicalRescueRequirement net θ x = .impossible := by
  obtain ⟨hgate, hchosen⟩ := (retained_iff net θ g hcan).mp hret
  rw [hr] at hchosen
  have hdiff := net.labelDistinctSource g x hr hs
  have hav := marked_own_available net θ.1 g hcan
  have hopen := marked_own_opened net θ g hcan
  rw [hr] at hav hopen
  unfold physicalRescueRequirement rescueRequirement
  rw [hchosen, hav, hopen, hgate]
  simp [hdiff]

/-- A retained pin on a row already represented by another edge contributes zero. -/
theorem exactAv_retained_row_zero (net : CompletePhysicalIncidence E B R) (S : Finset E)
    (F : E → RescueRequirement → Bool → ℝ) (g x : E) (hg : g ∈ S) (hx : x ∈ S)
    (hne : g ≠ x) (hr : net.row g = net.row x) (hF : F g = Ret)
    (h0 : ∀ fl, F x .impossible fl = 0) : exactAv net S F = 0 := by
  classical
  unfold exactAv
  apply Finset.sum_eq_zero
  intro θ _
  by_cases hc : ∀ e ∈ S, physicalCanonical net θ.1 e
  · rw [ite_eq_left hc]
    have hcg := hc g hg
    have hcx := hc x hx
    have hs : net.source g ≠ net.source x := by
      intro hs
      have hslot := (net.rowSlot (net.source g) g x (Or.inl rfl) (Or.inl hs.symm)).mpr hr
      unfold physicalCanonical at hcg hcx
      rw [← hcg, hs, ← hcx] at hslot
      exact hne (net.edge_ext g x hs (injection_injective _ hslot) hr)
    by_cases hret : physicalRescueRequirement net θ g = .retained
    · have hbad := retained_other_request_impossible net θ g x hr hs hcg hret
      rw [Finset.prod_eq_zero hx (by unfold reqVal; rw [hbad]; exact h0 _), mul_zero]
    · have hz : reqVal net θ (F g) g = 0 := by
        rw [hF]
        unfold reqVal Ret
        cases h : physicalRescueRequirement net θ g <;> simp_all
      rw [Finset.prod_eq_zero (f := fun e => reqVal net θ (F e) e) hg hz, mul_zero]
  · rw [ite_eq_right hc, mul_zero]

end PoissonReserve.Paper1
