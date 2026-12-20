module

public import PoissonReserve.Paper1.SlackSolo

/-!
# P3: the slack of two blocks joined in both directions is nonnegative
-/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] {o : Bool}

/-- The data of a residual pair: one free edge in each direction, each the only free input of
its receiver. -/
structure FreePair (net : RedirectionIncidence E B) (A : Finset E) (b c : B) (e f : E) : Prop where
  se : net.source e = b
  re : net.requester e = some c
  sf : net.source f = c
  rf : net.requester f = some b
  oe : e ∈ freeOut net A b
  of : f ∈ freeOut net A c
  ib : freeIn net A b = {f}
  ic : freeIn net A c = {e}

namespace FreePair
variable {net : RedirectionIncidence E B} {A : Finset E} {b c : B} {e f : E}

omit [Fintype B] in
theorem symm (p : FreePair net A b c e f) : FreePair net A c b f e :=
  ⟨p.sf, p.rf, p.se, p.re, p.of, p.oe, p.ic, p.ib⟩

omit [Fintype B] in
/-- A second output of `b` is not a return. -/
theorem other (p : FreePair net A b c e f) (g : B → ℕ → ℕ → ℝ) (θ : B → B → ℝ) (w : E)
    (hw : w ∈ freeOut net A b) (hne : w ≠ e) : revExtra net g θ A b w f = 0 := by
  unfold revExtra
  rw [ite_eq_right]
  rw [p.sf]
  intro h
  have : w ∈ freeIn net A c := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, h⟩
  rw [p.ic, Finset.mem_singleton] at this
  exact hne this

omit [Fintype B] in
theorem ret (p : FreePair net A b c e f) (g : B → ℕ → ℕ → ℝ) (θ : B → B → ℝ) :
    revExtra net g θ A b e f = θ b c * excOI (g c) (pinOut net A c) (pinIn net A c) := by
  unfold revExtra
  rw [p.sf, ite_eq_left p.re]

omit [Fintype B] in
theorem port_e (p : FreePair net A b c e f) : port net A e = some (isCT net A c) := by
  simp [port, p.re]

/-- Slack of a member with a single output. -/
theorem slack_one (p : FreePair net A b c e f) (h : ℝ) (θ : B → B → ℝ) (H : Bool → ℝ → ℝ)
    (π : PriceR ℝ) (y : E → ℝ) (hrec : recN net b = 0) (hO : freeOut net A b = {e}) :
    priceSlack o net h θ H π A y b =
      π.bud (pinOut net A b) (pinIn net A b) (pinShared net A b) 1 1 0 0 0 +
        π.lab (isCT net A b) - π.lab (isCT net A c) + (y e ^ 2 - 2 * y e) -
        2 * excOI (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) *
          (y e * y f * (1 + θ b c * excOI (topoFactor (blockMu o net c) h) (pinOut net A c)
            (pinIn net A c))) - H (isCT net A c) (y e) + H (isCT net A b) (y f) := by
  have hfs := freeShared_port net A b
  rw [hO, Finset.sum_singleton, p.port_e] at hfs
  rw [priceSlack_eq, hrec, hO, p.ib, hfs, bud_shift]
  simp only [Finset.card_singleton, Finset.sum_singleton, Finset.sum_empty, p.port_e, p.ret,
    Finset.erase_singleton, portVal, PriceR.fl, sz, Option.isSome_some, ite_true, Nat.cast_one]
  ring

/-- Slack of a member with two outputs. -/
theorem slack_two (p : FreePair net A b c e f) (h : ℝ) (θ : B → B → ℝ) (H : Bool → ℝ → ℝ)
    (π : PriceR ℝ) (y : E → ℝ) (hrec : recN net b = 0) (w : E) (hw : w ≠ e)
    (hO : freeOut net A b = {e, w}) :
    priceSlack o net h θ H π A y b =
      π.bud (pinOut net A b) (pinIn net A b) (pinShared net A b) 2 (1 + sz (port net A w)) 0
          (π.fl (port net A w)) 0 +
        π.lab (isCT net A b) - π.lab (isCT net A c) + (y e ^ 2 - 2 * y e) +
        (y w ^ 2 - 2 * y w - portVal H (.free (port net A w)) (y w)) -
        2 * excOO (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) * (y e * y w) -
        2 * excOI (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) *
          (y e * y f * (1 + θ b c * excOI (topoFactor (blockMu o net c) h) (pinOut net A c)
            (pinIn net A c)) + y w * y f) - H (isCT net A c) (y e) + H (isCT net A b) (y f) := by
  have hfs := freeShared_port net A b
  rw [hO, Finset.sum_pair hw.symm, p.port_e] at hfs
  rw [priceSlack_eq, hrec, hO, p.ib, hfs, pair_sum y e w hw.symm, bud_shift,
    bud_shift π _ _ _ _ _ _ 0 (π.fl (port net A w))]
  have ho := p.other (fun b => topoFactor (blockMu o net b) h) θ w (by rw [hO]; simp) hw
  rw [Finset.card_pair hw.symm, Finset.sum_pair hw.symm, Finset.sum_pair hw.symm,
    Finset.sum_pair hw.symm]
  simp only [Finset.card_singleton, Finset.sum_singleton, Finset.sum_empty, p.port_e, p.ret, ho,
    Finset.erase_singleton, portVal, PriceR.fl, sz, Option.isSome_some, ite_true, Nat.cast_one]
  ring

end FreePair

theorem par_mono {a a' b b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ a') (h2 : b ≤ b') :
    a + b + a * b ≤ a' + b' + a' * b' := by
  have := mul_le_mul h1 h2 hb (ha.trans h1)
  linarith

/-- **Residual pairs**: one member is a transit without pinned output. -/
theorem freePair_nonneg (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (X : ℚ)
    (hX : timeX h ≤ X) (hX1 : X ≤ 1/4) (θ : B → B → ℝ) (H : Bool → ℝ → ℝ) (π : PriceR ℝ)
    (hloc : LocalOk o X H π) (A : Finset E) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) (b c : B) (e f : E)
    (p : FreePair net A b c e f) (hb : recN net b = 0) (hc : recN net c = 0)
    (hθ : θ b c = 1/2) (hθ' : θ c b = 1/2)
    (hT : pinOut net A b + (freeOut net A b).card = 1) :
    0 ≤ priceSlack o net h θ H π A y b + priceSlack o net h θ H π A y c := by
  have tb := block_incidence_le net b
  have oc := block_out_le net c
  have tc := block_incidence_le net c
  rw [← card_free_out net A, ← card_free_in net A] at tb tc
  rw [← card_free_out net A] at oc
  have ib1 : (freeIn net A b).card = 1 := by rw [p.ib]; simp
  have ic1 : (freeIn net A c).card = 1 := by rw [p.ic]; simp
  have ob1 : 1 ≤ (freeOut net A b).card := Finset.card_pos.2 ⟨e, p.oe⟩
  have oc1 : 1 ≤ (freeOut net A c).card := Finset.card_pos.2 ⟨f, p.of⟩
  have kb : pinOut net A b = 0 := by omega
  have hOb : freeOut net A b = {e} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show (freeOut net A b).card = 1 by omega)
    have := p.oe
    rw [hx, Finset.mem_singleton] at this
    rw [hx, this]
  have mub := blockMu_notFull (o := o) net A b (Or.inl (by omega))
  have ksb := card_private net A b
  have ksc := card_private net A c
  obtain ⟨t, ht⟩ : ∃ t : Bool, pinIn net A b = t.toNat := by
    rcases Nat.lt_or_ge 0 (pinIn net A b) with h' | h'
    · exact ⟨true, by simp; omega⟩
    · exact ⟨false, by simp; omega⟩
  have cob : 0 ≤ excOI (topoFactor (1/2) h) 0 t.toNat ∧
      excOI (topoFactor (1/2) h) 0 t.toNat ≤ (cT X t : ℚ) := by
    have hn := exc_nonneg h0 (1/2) le_rfl (by norm_num) h1
    cases t
    · exact ⟨hn.1, excOI_T0_le h0 hX hX1⟩
    · exact ⟨hn.2.2.1 rfl, excOI_T1_le h0 hX hX1 h1⟩
  have sb := p.slack_one (o := o) h θ H π y hb hOb
  rw [mub, kb, ht, hθ, show pinShared net A b = 0 by omega] at sb
  have hyy := mul_nonneg (hy e) (hy f)
  rcases Nat.lt_or_ge (freeOut net A c).card 2 with o2 | o2
  · have hOc : freeOut net A c = {f} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show (freeOut net A c).card = 1 by omega)
      have := p.of
      rw [hx, Finset.mem_singleton] at this
      rw [hx, this]
    have sc := p.symm.slack_one (o := o) h θ H π y hc hOc
    rw [hθ', mub, kb, ht] at sc
    rcases Nat.lt_or_ge 0 (pinOut net A c) with k0 | k0
    · have kc : pinOut net A c = 1 := by omega
      have lc : pinIn net A c = 0 := by omega
      obtain ⟨s, hs⟩ : ∃ s : Bool, pinShared net A c = s.toNat := by
        rcases Nat.lt_or_ge 0 (pinShared net A c) with h' | h'
        · exact ⟨true, by simp; omega⟩
        · exact ⟨false, by simp; omega⟩
      have muc := blockMu_full (o := o) net A c (by omega) (by omega)
      have fsc : freeShared net A c = 1 := by
        rw [freeShared_port, hOc, Finset.sum_singleton, p.symm.port_e]; simp [sz]
      rw [fsc, hs, Nat.add_comm] at muc
      rw [muc, kc, lc] at sb sc
      rw [hs] at sc
      have coc := excOI_10_le (o := o) h0 hX hX1 (1 + s.toNat)
      have coc0 := (exc_nonneg h0 _ (topologyCoeff_bounds (o := o) (1 + s.toNat)).1
        (by linarith [(topologyCoeff_bounds (o := o) (1 + s.toNat)).2]) h1).2.1
      have hz := hloc.tt t (.C s) (y e) (y f) (hy e) (hy f)
      have hp := mul_le_mul_of_nonneg_right (par_mono cob.1 coc0 cob.2 coc) hyy
      simp only [LocalOk.trBud, Tr.coef, par] at hz
      push_cast at hz
      rw [sb, sc]
      nlinarith
    · have kc : pinOut net A c = 0 := by omega
      have muc := blockMu_notFull (o := o) net A c (Or.inl (by omega))
      obtain ⟨t', ht'⟩ : ∃ t : Bool, pinIn net A c = t.toNat := by
        rcases Nat.lt_or_ge 0 (pinIn net A c) with h' | h'
        · exact ⟨true, by simp; omega⟩
        · exact ⟨false, by simp; omega⟩
      have coc : 0 ≤ excOI (topoFactor (1/2) h) 0 t'.toNat ∧
          excOI (topoFactor (1/2) h) 0 t'.toNat ≤ (cT X t' : ℚ) := by
        have hn := exc_nonneg h0 (1/2) le_rfl (by norm_num) h1
        cases t'
        · exact ⟨hn.1, excOI_T0_le h0 hX hX1⟩
        · exact ⟨hn.2.2.1 rfl, excOI_T1_le h0 hX hX1 h1⟩
      rw [muc, kc, ht'] at sb sc
      rw [show pinShared net A c = 0 by omega] at sc
      have hz := hloc.tt t (.T t') (y e) (y f) (hy e) (hy f)
      have hp := mul_le_mul_of_nonneg_right (par_mono cob.1 coc.1 cob.2 coc.2) hyy
      simp only [LocalOk.trBud, Tr.coef, par] at hz
      push_cast at hz
      rw [sb, sc]
      nlinarith
  · have kc : pinOut net A c = 0 := by omega
    have lc : pinIn net A c = 0 := by omega
    obtain ⟨w, hw, hOc⟩ : ∃ w, w ≠ f ∧ freeOut net A c = {f, w} := by
      obtain ⟨u, v, huv, hx⟩ := Finset.card_eq_two.1 (show (freeOut net A c).card = 2 by omega)
      have := p.of
      rw [hx, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨v, huv.symm, hx⟩
      · exact ⟨u, huv, by rw [hx, Finset.pair_comm]⟩
    have sc := p.symm.slack_two (o := o) h θ H π y hc w hw hOc
    have muc := blockMu_full (o := o) net A c (by omega) (by omega)
    have fsc : freeShared net A c = 1 + sz (port net A w) := by
      rw [freeShared_port, hOc, Finset.sum_pair hw.symm, p.symm.port_e]; simp [sz]
    rw [fsc, show pinShared net A c = 0 by omega, Nat.zero_add] at muc
    rw [hθ', mub, kb, ht, muc, kc, lc, show pinShared net A c = 0 by omega, excOO_00] at sc
    rw [muc, kc, lc] at sb
    have coc := excOI_00_le (o := o) h0 hX hX1 (1 + sz (port net A w))
    have coc0 := (exc_nonneg h0 _ (topologyCoeff_bounds (o := o) (1 + sz (port net A w))).1
      (by linarith [(topologyCoeff_bounds (o := o) (1 + sz (port net A w))).2]) h1).1
    have hz := hloc.at_ t (port net A w) (y e) (y f) (y w) (hy e) (hy f) (hy w)
    have hp := mul_le_mul_of_nonneg_right (par_mono coc0 cob.1 coc cob.2) hyy
    have hq := mul_le_mul_of_nonneg_right coc (mul_nonneg (hy e) (hy w))
    simp only [par, LocalOk.pv] at hz
    push_cast at hz
    rw [sb, sc]
    nlinarith

end PoissonReserve.Paper1
