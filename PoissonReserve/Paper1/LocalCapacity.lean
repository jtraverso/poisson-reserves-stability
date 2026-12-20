module

public import PoissonReserve.Paper1.SlackReciprocal

/-!
# P3: certified prices give capacities of the topology tensor

`σ` exchanges the members of a reciprocal pair and of a residual pair of transits. The extra of
a reverse pair is paid by the block with two free inputs when only one member is of that kind,
and is split evenly otherwise.
-/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] {o : Bool}

open Classical in
def revWeight (net : RedirectionIncidence E B) (A : Finset E) (b c : B) : ℝ :=
  if IsOII net A b ∧ ¬ IsOII net A c then 1 else if ¬ IsOII net A b ∧ IsOII net A c then 0 else 1/2

omit [Fintype B] in
theorem revWeight_add (net : RedirectionIncidence E B) (A : Finset E) (b c : B) (_ : b ≠ c) :
    revWeight net A b c + revWeight net A c b = 1 := by
  unfold revWeight
  by_cases h1 : IsOII net A b <;> by_cases h2 : IsOII net A c <;> simp [h1, h2] <;> norm_num

omit [Fintype B] in
theorem revWeight_bounds (net : RedirectionIncidence E B) (A : Finset E) (b c : B) :
    0 ≤ revWeight net A b c ∧ revWeight net A b c ≤ 1 := by
  unfold revWeight; split_ifs <;> norm_num

/-- Free edges in both directions. -/
def FreeRev (net : RedirectionIncidence E B) (A : Finset E) (b c : B) : Prop :=
  ∃ e f, e ∉ A ∧ f ∉ A ∧ net.source e = b ∧ net.requester e = some c ∧ net.source f = c ∧
    net.requester f = some b

/-- Blocks treated together. -/
def Tied (net : RedirectionIncidence E B) (A : Finset E) (b c : B) : Prop :=
  Reciprocal net b c ∨ (FreeRev net A b c ∧ ¬ IsOII net A b ∧ ¬ IsOII net A c ∧
    recN net b = 0 ∧ recN net c = 0)

omit [Fintype B] in
theorem Reciprocal.symm' {net : RedirectionIncidence E B} {b c : B} (h : Reciprocal net b c) :
    Reciprocal net c b := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem Tied.symm' {net : RedirectionIncidence E B} {A : Finset E} {b c : B} (h : Tied net A b c) :
    Tied net A c b := by
  rcases h with h | ⟨⟨e, f, a1, a2, a3, a4, a5, a6⟩, h2, h3, h4, h5⟩
  · exact Or.inl h.symm'
  · exact Or.inr ⟨⟨f, e, a2, a1, a5, a6, a3, a4⟩, h3, h2, h5, h4⟩

omit [Fintype B] in
theorem freeIn_single (net : RedirectionIncidence E B) (A : Finset E) (b : B) (e f : E)
    (he : e ∈ freeOut net A b) (hf : f ∈ freeIn net A b) (hb : ¬ IsOII net A b) :
    freeIn net A b = {f} := by
  have h1 := block_incidence_le net b
  rw [← card_free_out net A, ← card_free_in net A] at h1
  have h2 : 1 ≤ (freeOut net A b).card := Finset.card_pos.2 ⟨e, he⟩
  have h3 : 1 ≤ (freeIn net A b).card := Finset.card_pos.2 ⟨f, hf⟩
  have h4 : (freeIn net A b).card = 1 := by
    by_contra hn
    exact hb ⟨by omega, by omega⟩
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 h4
  rw [hg, Finset.mem_singleton] at hf
  rw [hg, hf]

omit [Fintype B] in
theorem full_input_unique (net : RedirectionIncidence E B) (b : B) (h : FullOOI net b) (f f' : E)
    (hf : net.requester f = some b) (hf' : net.requester f' = some b) : f = f' := by
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 h.2
  have m : ∀ a, net.requester a = some b → a = g := fun a ha => by
    have : a ∈ incomingEdges net.requester Finset.univ b := by simp [incomingEdges, ha]
    rwa [hg, Finset.mem_singleton] at this
  rw [m f hf, m f' hf']

theorem recN_one_iff (net : RedirectionIncidence E B) (b : B) :
    recN net b = 1 ↔ ∃ c, Reciprocal net b c := by
  classical
  unfold recN reciprocalBlocks
  simp

theorem recN_zero_iff (net : RedirectionIncidence E B) (b : B) :
    recN net b = 0 ↔ ¬ ∃ c, Reciprocal net b c := by
  rw [← recN_one_iff]
  unfold recN; split_ifs <;> simp

theorem tied_unique (net : RedirectionIncidence E B) (A : Finset E) (b c c' : B)
    (h : Tied net A b c) (h' : Tied net A b c') : c = c' := by
  rcases h with h | ⟨⟨e, f, a1, a2, a3, a4, a5, a6⟩, h2, h3, h4, h5⟩ <;>
    rcases h' with h' | ⟨⟨e', f', b1, b2, b3, b4, b5, b6⟩, k2, k3, k4, k5⟩
  · obtain ⟨hb, -, -, f, hf, hf'⟩ := h
    obtain ⟨-, -, -, g, hg, hg'⟩ := h'
    rw [← hf, ← hg, full_input_unique net b hb f g hf' hg']
  · exact absurd ⟨c, h⟩ ((recN_zero_iff net b).1 k4)
  · exact absurd ⟨c', h'⟩ ((recN_zero_iff net b).1 h4)
  · have u := freeIn_single net A b e f (by simp [freeOut, a1, a3]) (by simp [freeIn, a2, a6]) h2
    have v : f' ∈ freeIn net A b := by simp [freeIn, b2, b6]
    rw [u, Finset.mem_singleton] at v
    rw [← a5, ← b5, v]

open Classical in
/-- Partner of a block, itself when it is not tied. -/
def partner (net : RedirectionIncidence E B) (A : Finset E) (b : B) : B :=
  if h : ∃ c, Tied net A b c then h.choose else b

theorem partner_tied (net : RedirectionIncidence E B) (A : Finset E) (b c : B)
    (h : Tied net A b c) : partner net A b = c := by
  have hex : ∃ c, Tied net A b c := ⟨c, h⟩
  unfold partner
  rw [dite_eq_left hex]
  exact tied_unique net A b _ c hex.choose_spec h

theorem partner_free (net : RedirectionIncidence E B) (A : Finset E) (b : B)
    (h : ¬ ∃ c, Tied net A b c) : partner net A b = b := by
  unfold partner; rw [dite_eq_right h]

theorem partner_invol (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    partner net A (partner net A b) = b := by
  by_cases h : ∃ c, Tied net A b c
  · obtain ⟨c, hc⟩ := h
    rw [partner_tied net A b c hc, partner_tied net A c b hc.symm']
  · rw [partner_free net A b h, partner_free net A b h]

omit [Fintype B] in
theorem reciprocal_half (net : RedirectionIncidence E B) (b c : B) (e f : E)
    (hb : FullOOI net b) (hc : FullOOI net c) (h1 : net.source e = b)
    (h2 : net.requester e = some c) (h3 : net.source f = c) (h4 : net.requester f = some b) :
    ∃ x, Half net b c e f x := by
  obtain ⟨u, v, huv, hx⟩ := Finset.card_eq_two.1 hb.1
  have hm : ∀ a, net.source a = b ↔ a = u ∨ a = v := fun a => by
    have : a ∈ outgoingEdges net.source Finset.univ b ↔ a ∈ ({u, v} : Finset E) := by rw [hx]
    simpa [outgoingEdges] using this
  obtain ⟨x, hxe, hout⟩ : ∃ x, x ≠ e ∧ ∀ a, net.source a = b ↔ a = e ∨ a = x := by
    rcases (hm e).1 h1 with rfl | rfl
    · exact ⟨v, huv.symm, hm⟩
    · exact ⟨u, huv, fun a => by rw [hm, or_comm]⟩
  exact ⟨x, hxe, h2, h3, hout, fun a => ⟨fun h => full_input_unique net b hb a f h h4,
    fun h => by rw [h, h4]⟩, fun h => hxe (full_input_unique net c hc x e h h2)⟩

/-- **Local inequality of every network.** -/
theorem slack_nonneg (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (X : ℚ)
    (hX : timeX h ≤ X) (hX1 : X ≤ 1/4) (H : Bool → ℝ → ℝ) (π : PriceR ℝ)
    (hloc : LocalOk o X H π) (A : Finset E) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) (b : B) :
    0 ≤ priceSlack o net h (revWeight net A) H π A y b +
      priceSlack o net h (revWeight net A) H π A y (partner net A b) := by
  by_cases hex : ∃ c, Tied net A b c
  · obtain ⟨c, hc⟩ := hex
    rw [partner_tied net A b c hc]
    rcases hc with hc | ⟨⟨e, f, a1, a2, a3, a4, a5, a6⟩, h2, h3, h4, h5⟩
    · have hrb := (recN_one_iff net b).2 ⟨c, hc⟩
      have hrc := (recN_one_iff net c).2 ⟨b, hc.symm'⟩
      obtain ⟨fb, fc, ⟨e, e1, e2⟩, f, f1, f2⟩ := hc
      obtain ⟨x, hx⟩ := reciprocal_half net b c e f fb fc e1 e2 f1 f2
      obtain ⟨w, hw⟩ := reciprocal_half net c b f e fc fb f1 f2 e1 e2
      have nb : ∀ d, FullOOI net d → ¬ IsOII net A d := fun d hd ho => by
        have := card_free_in net A d
        rw [hd.2, ho.2] at this; omega
      exact reciprocal_nonneg net h h0 h1 X hX hX1 _ H π hloc A y hy b c e f x w hx hw hrb hrc
        (by simp [revWeight, nb b fb, nb c fc]) (by simp [revWeight, nb b fb, nb c fc])
    · have oe : e ∈ freeOut net A b := by simp [freeOut, a1, a3]
      have of : f ∈ freeOut net A c := by simp [freeOut, a2, a5]
      have ie : e ∈ freeIn net A c := by simp [freeIn, a1, a4]
      have if' : f ∈ freeIn net A b := by simp [freeIn, a2, a6]
      have p : FreePair net A b c e f := ⟨a3, a4, a5, a6, oe, of,
        freeIn_single net A b e f oe if' h2, freeIn_single net A c f e of ie h3⟩
      have w1 : revWeight net A b c = 1/2 := by simp [revWeight, h2, h3]
      have w2 : revWeight net A c b = 1/2 := by simp [revWeight, h2, h3]
      by_cases hT : pinOut net A b + (freeOut net A b).card = 1
      · exact freePair_nonneg net h h0 h1 X hX hX1 _ H π hloc A y hy b c e f p h4 h5 w1 w2 hT
      · by_cases hT' : pinOut net A c + (freeOut net A c).card = 1
        · rw [add_comm]
          exact freePair_nonneg net h h0 h1 X hX hX1 _ H π hloc A y hy c b f e p.symm h5 h4 w2 w1 hT'
        · exfalso
          refine (recN_zero_iff net b).1 h4 ⟨c, ?_⟩
          have full : ∀ d, (freeOut net A d).card ≠ 0 → (freeIn net A d).card = 1 →
              pinOut net A d + (freeOut net A d).card ≠ 1 → FullOOI net d := by
            intro d d1 d2 d3
            have t1 := block_out_le net d
            have t2 := block_incidence_le net d
            rw [← card_free_out net A] at t1 t2
            rw [← card_free_in net A] at t2
            exact ⟨by rw [← card_free_out net A]; omega, by rw [← card_free_in net A]; omega⟩
          exact ⟨full b (Finset.card_ne_zero_of_mem oe) (by rw [p.ib]; simp) hT,
            full c (Finset.card_ne_zero_of_mem of) (by rw [p.ic]; simp) hT',
            ⟨e, a3, a4⟩, f, a5, a6⟩
  · rw [partner_free net A b hex]
    have hrec : recN net b = 0 := (recN_zero_iff net b).2 fun ⟨c, hc⟩ => hex ⟨c, Or.inl hc⟩
    -- a free return joins `b` to a block with two free inputs, or `b` is one
    have hret : ∀ e ∈ freeOut net A b, ∀ f ∈ freeIn net A b,
        net.requester e = some (net.source f) →
          IsOII net A b ∨ IsOII net A (net.source f) := by
      intro e he f hf hr
      by_contra hn
      rw [not_or] at hn
      have e1 := Finset.mem_filter.1 he
      have f1 := Finset.mem_filter.1 hf
      refine hex ⟨net.source f, Or.inr ⟨⟨e, f, Finset.mem_compl.1 e1.1, Finset.mem_compl.1 f1.1,
        e1.2, hr, rfl, f1.2⟩, hn.1, hn.2, hrec, ?_⟩⟩
      rw [recN_zero_iff]
      rintro ⟨d, hd⟩
      obtain ⟨g, g1, g2⟩ := hd.2.2.2
      have : e = g := full_input_unique net _ hd.1 e g hr g2
      rw [← this, e1.2] at g1
      rw [← g1] at hd
      exact hex ⟨_, Or.inl hd.symm'⟩
    have hs : 0 ≤ priceSlack o net h (revWeight net A) H π A y b := by
      refine solo_nonneg net h h0 h1 X hX hX1 _ H π hloc A y hy b hrec ?_ ?_
      · intro hb e he f hf
        unfold revExtra
        split_ifs with hr
        · have := (hret e he f hf hr).resolve_left hb
          simp [revWeight, hb, this]
        · rfl
      · intro hb e he f hf f' hf' hne u v hu hv
        -- bound of one return
        have one : ∀ g ∈ freeIn net A b, ∀ t, t = revExtra net
            (fun b => topoFactor (blockMu o net b) h) (revWeight net A) A b e g → 0 ≤ t ∧ t ≤ 1/3 := by
          intro g hg t ht
          unfold revExtra at ht
          split_ifs at ht with hr
          · have g1 := Finset.mem_filter.1 hg
            have e1 := Finset.mem_filter.1 he
            set c := net.source g with hcd
            have og : g ∈ freeOut net A c := Finset.mem_filter.2 ⟨g1.1, rfl⟩
            have ig : e ∈ freeIn net A c := Finset.mem_filter.2 ⟨e1.1, hr⟩
            have t2 := block_incidence_le net c
            rw [← card_free_out net A, ← card_free_in net A] at t2
            have o1 : 1 ≤ (freeOut net A c).card := Finset.card_pos.2 ⟨g, og⟩
            have i1 : 1 ≤ (freeIn net A c).card := Finset.card_pos.2 ⟨e, ig⟩
            have hn := exc_nonneg h0 _ (blockMu_ge (o := o) net c) (blockMu_le_one (o := o) net c) h1
            have hb2 : 0 ≤ excOI (topoFactor (blockMu o net c) h) (pinOut net A c) (pinIn net A c) ∧
                excOI (topoFactor (blockMu o net c) h) (pinOut net A c) (pinIn net A c) ≤ 1/3 := by
              rcases (by omega : (pinOut net A c = 0 ∧ pinIn net A c = 0) ∨
                (pinOut net A c = 1 ∧ pinIn net A c = 0) ∨
                (pinOut net A c = 0 ∧ pinIn net A c = 1)) with ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩
              · rw [k, l]
                refine ⟨hn.1, hn.2.2.2.1.trans ?_⟩
                have := blockMu_le_one (o := o) net c; linarith
              · rw [k, l]; exact ⟨hn.2.1, hn.2.2.2.2.1⟩
              · have hm := blockMu_notFull (o := o) net A c (Or.inl (by omega))
                rw [k, l]; exact ⟨hn.2.2.1 hm, hn.2.2.2.2.2 hm⟩
            have hw := revWeight_bounds net A b c
            rw [ht]
            exact ⟨mul_nonneg hw.1 hb2.1, (mul_le_of_le_one_left hb2.1 hw.2).trans hb2.2⟩
          · rw [ht]; norm_num
        have hu1 := one f hf u hu
        have hv1 := one f' hf' v hv
        refine ⟨hu1.1, hv1.1, ?_⟩
        by_cases r1 : net.requester e = some (net.source f)
        · by_cases r2 : net.requester e = some (net.source f')
          · right; right
            have hcc : net.source f' = net.source f := by
              rw [r1] at r2; exact (Option.some.inj r2).symm
            have e1 := Finset.mem_filter.1 he
            have g1 := Finset.mem_filter.1 hf
            have g2 := Finset.mem_filter.1 hf'
            set c := net.source f with hcd
            have sub : ({f, f'} : Finset E) ⊆ freeOut net A c := by
              intro a ha
              rcases Finset.mem_insert.1 ha with rfl | ha
              · exact Finset.mem_filter.2 ⟨g1.1, rfl⟩
              · rw [Finset.mem_singleton.1 ha]; exact Finset.mem_filter.2 ⟨g2.1, hcc⟩
            have o2 := Finset.card_le_card sub
            rw [Finset.card_pair hne] at o2
            have i1 : 1 ≤ (freeIn net A c).card :=
              Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨e1.1, r1⟩⟩
            have t1 := block_out_le net c
            have t2 := block_incidence_le net c
            rw [← card_free_out net A] at t1 t2
            rw [← card_free_in net A] at t2
            have k : pinOut net A c = 0 := by omega
            have l : pinIn net A c = 0 := by omega
            have hm : blockMu o net c ≤ 53/100 := by
              unfold blockMu; split_ifs
              · exact (topologyCoeff_bounds _).2
              · norm_num
            have hn := exc_nonneg h0 _ (blockMu_ge (o := o) net c) (blockMu_le_one (o := o) net c) h1
            have hw := revWeight_bounds net A b c
            have key : revWeight net A b c *
                excOI (topoFactor (blockMu o net c) h) (pinOut net A c) (pinIn net A c) ≤ 53/400 := by
              rw [k, l]
              refine (mul_le_of_le_one_left hn.1 hw.2).trans (hn.2.2.2.1.trans ?_)
              linarith
            unfold revExtra at hu hv
            rw [ite_eq_left r1] at hu
            rw [ite_eq_left r2, hcc] at hv
            exact ⟨by rw [hu]; exact key, by rw [hv]; exact key⟩
          · right; left
            refine ⟨hu1.2, ?_⟩
            rw [hv]; unfold revExtra; rw [ite_eq_right r2]
        · left
          refine ⟨?_, hv1.2⟩
          rw [hu]; unfold revExtra; rw [ite_eq_right r1]
    linarith

/-- **Capacities from certified prices.** -/
theorem capacity_of_localOk (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (X : ℚ) (hX : timeX h ≤ X) (hX1 : X ≤ 1/4) (H : Bool → ℝ → ℝ) (π : PriceR ℝ)
    (hloc : LocalOk o X H π) (A : Finset E) (K : ℝ) (hK : 0 < K)
    (hline : π.d * Fintype.card B + π.w * Fintype.card E + (π.u - π.w) * A.card +
        π.qh * (reciprocalBlocks net).card + π.vB * (branchBlocks net).card -
        π.t * ((A.filter fun e => net.requester e = none).card : ℝ) ≤ K) :
    Capacity (topologyArray net (blockMu o net) h) A K := by
  refine capacity_of_price net h h0 h1 (revWeight net A) (revWeight_add net A) A H (isCT net A)
    π.toPrice K hK ?_ (partner net A) (partner_invol net A) ?_
  · simp only [PriceR.toPrice]
    have : 2 * π.qh * (((reciprocalBlocks net).card : ℝ) / 2) =
        π.qh * (reciprocalBlocks net).card := by ring
    rw [this]; exact hline
  · intro y hy b
    exact slack_nonneg net h h0 h1 X hX hX1 H π hloc A y hy b

end PoissonReserve.Paper1
