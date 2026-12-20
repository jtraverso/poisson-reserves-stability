module

public import PoissonReserve.Paper1.WarmSound

/-!
# The warm-window record theorem

`warm_record`: a record passing `recOK` gives the conclusion of `WarmObligation` for every network
whose densities lie in its box.  Two cases:

* plain (unweighted records, or `t = (j-1)/s < 1/4`): no private set, `β = α = 0`, the capacity
  of each depth is the cell line;
* weighted (`t ≥ 1/4`): private set `privEdges`, early depths `a ≤ A₀ = ⌊L s⌋` use the credit
  lines and the affine reserve, `β, α` follow the weighted schedule and the root bonus is
  `bonus_cert_sound`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1
open R019 R018

theorem tcell_late {R : WRec} {tc : TCell} (h : tcellOK R tc = true) (he : tc.early = false)
    (hw : R.weighted = true) : R.bc.L ≤ tc.c.l := by
  unfold tcellOK at h
  split at h
  · simp at h
  · simp only [he, hw, Bool.false_eq_true, ite_false, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

theorem tcell_early {R : WRec} {tc : TCell} (h : tcellOK R tc = true) (he : tc.early = true) :
    R.weighted = true ∧ tc.c.h ≤ R.bc.L ∧ 0 < tc.c.α + tc.c.β * tc.c.l ∧
    0 < tc.c.α + tc.c.β * tc.c.h ∧
    R.k ≤ tc.c.α + (tc.c.β - stepQ R.bc.τ0 R.bc.τc tc.c.l) * tc.c.l ∧
    R.k ≤ tc.c.α + (tc.c.β - stepQ R.bc.τ0 R.bc.τc tc.c.l) * tc.c.h ∧
    stepQ R.bc.d0 R.bc.dc tc.c.l *
      max (tc.c.α + tc.c.β * tc.c.l) (tc.c.α + tc.c.β * tc.c.h) ^ 2 ≤ 1 := by
  unfold tcellOK at h
  split at h
  · simp at h
  · simp only [he, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨hw, hh⟩, -⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩ := h
    exact ⟨hw, hh, h1, h2, h3, h4, h5⟩

theorem piece_cases {R : WRec} {pc : Piece} (h : pieceBonusOK R pc = true) :
    (pc.A0 = 0 ∧ pc.A1 = 0 ∧ pc.B0 = 0 ∧ pc.B1 = 0) ∨
    (R.weighted = true ∧ 1 / 4 ≤ pc.l ∧ pc.A0 = R.bc.A0 ∧ pc.A1 = R.bc.A1 ∧ pc.B0 = R.bc.B0 ∧
      pc.B1 = R.bc.B1) := by
  unfold pieceBonusOK zeroBonus at h
  split_ifs at h with hw
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl h.2
    · exact Or.inr ⟨hw, h⟩
  · simp only [decide_eq_true_eq] at h; exact Or.inl h

theorem weightedOK_facts {R : WRec} (h : weightedOK R = true) :
    bonusOK R.bc = true ∧ 0 < R.bc.L ∧ R.bc.L < 1 / 4 ∧ R.bc.v = 1 / 48 ∧ 0 < R.bc.f ∧
    0 ≤ R.bc.w0 ∧ 0 ≤ R.k - 2 * R.bc.E * R.bc.w0 - 2 * R.bc.f ∧
    1 ≤ (R.k - 2 * R.bc.E * R.bc.w0 - 2 * R.bc.f) * 48 ∧
    0 ≤ R.bc.w0 - (R.bc.w1 + R.bc.wp) * R.bc.L ∧
    R.bc.w0 ≤ (resConst R.sib).1 + (resConst R.sib).2.1 * R.b0 -
      (resConst R.sib).2.2.1 * R.rhi ∧
    (resConst R.sib).2.2.2.1 ≤ R.bc.w1 ∧ (resConst R.sib).2.2.2.2 ≤ R.bc.wp ∧
    ∃ tc ∈ R.tcells, tc.early = true ∧ tc.c.h = R.bc.L := by
  simp only [weightedOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

theorem rec_goodCell {R : WRec} (hR : recOK R = true) {tc : TCell} (htc : tc ∈ R.tcells) :
    cellGood R.cert.g R.cert.S0 R.cert.A R.cert.B R.cert.err R.cert.hs tc.c = true := by
  obtain ⟨hcert, hcells, -⟩ := recOK_facts hR
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hcert
  obtain ⟨-, -, -, -, -, -, -, -, -, hcf, -⟩ := hcert
  refine cellsFrom_mem_ok _ R.cert.cells 0 hcf _ ?_
  rw [hcells]; exact List.mem_map.2 ⟨tc, htc, rfl⟩

/-- The cells cover `[0,2]`, early cells covering `[0,L]`. -/
theorem rec_cells {R : WRec} (hR : recOK R = true) (z : ℝ) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    ∃ tc ∈ R.tcells, (tc.c.l : ℝ) ≤ z ∧ z ≤ tc.c.h ∧
      (R.weighted = true → z ≤ R.bc.L → tc.early = true) := by
  obtain ⟨hcert, hcells, -, -, -, -, htc, -, hw⟩ := recOK_facts hR
  have hok := hcert
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hok
  obtain ⟨-, -, -, -, -, -, -, -, -, hcf, -⟩ := hok
  have hcov := cellsFrom_cover _ (fun c h => cellGood_lt h) R.cert.cells 0 hcf
  obtain ⟨c, hc, -, h1, h2⟩ := hcov z (by simpa using hz0) hz2
  rw [hcells] at hc
  obtain ⟨tc, htcm, rfl⟩ := List.mem_map.1 hc
  cases hE : tc.early
  · by_cases hwz : R.weighted = true ∧ z ≤ R.bc.L
    · have hL := tcell_late (htc tc htcm) hE hwz.1
      have hzL : z = R.bc.L := le_antisymm hwz.2 (le_trans (by exact_mod_cast hL) h1)
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, tc', htc', he', hh'⟩ :=
        weightedOK_facts (hw hwz.1)
      have hlt := cellGood_lt (rec_goodCell hR htc')
      refine ⟨tc', htc', ?_, ?_, fun _ _ => he'⟩
      · rw [hzL]; have : tc'.c.l ≤ R.bc.L := hh' ▸ hlt.le; exact_mod_cast this
      · rw [hzL, hh']
    · exact ⟨tc, htcm, h1, h2, fun hw' hz' => absurd ⟨hw', hz'⟩ hwz⟩
  · exact ⟨tc, htcm, h1, h2, fun _ _ => hE⟩

theorem reserve_combine {s Bc Δ a p w0 w1 wp C0 S8 X Y Z b0 rhi V : ℝ}
    (hs : 0 < s) (hS8 : 0 ≤ S8) (hX : 0 ≤ X) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hB : b0 * s ≤ Bc) (hΔ : Δ ≤ rhi * s) (hw0 : w0 ≤ C0 + S8 * b0 - X * rhi)
    (hw1 : Y ≤ w1) (hwp : Z ≤ wp) (hV : C0 * s + S8 * Bc - X * Δ - Y * a - Z * p ≤ V) :
    (w0 - w1 * a / s) * s - wp * p ≤ V := by
  have e : (w0 - w1 * a / s) * s = w0 * s - w1 * a := by field_simp
  rw [e]
  have k1 := mul_le_mul_of_nonneg_left hB hS8
  have k2 := mul_le_mul_of_nonneg_left hΔ hX
  have k3 := mul_le_mul_of_nonneg_right hw1 ha
  have k4 := mul_le_mul_of_nonneg_right hwp hp
  have k5 := mul_le_mul_of_nonneg_right hw0 hs.le
  nlinarith

theorem affine_upper {α β M l h z : ℝ} (hl : α + β * l ≤ M) (hh : α + β * h ≤ M)
    (hlz : l ≤ z) (hzh : z ≤ h) : α + β * z ≤ M := by
  have := affine_between (I := α) (sl := β) (α := M) (β := 0) (by linarith) (by linarith) hlz hzh
  linarith

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- The reserve of a weighted record. -/
theorem rec_reserve {R : WRec} (hR : recOK R = true) (hwR : R.weighted = true)
    (net : RedirectionIncidence E B) (hbox : InBox R net) (hrhi : rDen net ≤ R.rhi)
    (hs : 0 < (Fintype.card B : ℝ)) (u : ℝ) (hu0 : 49 / 50 ≤ u) (hu1 : u ≤ 1) (A : Finset E)
    (κ : ℝ) (hκ : 0 < κ) (hcap : Capacity (topologyArray net (blockMu false net) u) A κ) :
    ∃ v : E → ℝ, (∀ e, 0 ≤ v e) ∧
      (∀ e ∈ Aᶜ, (∑ f ∈ Aᶜ, condMatrix (topologyArray net (blockMu false net) u) A e f * v f) ≤
        privInd (privEdges net) e) ∧
      ((R.bc.w0 : ℝ) - R.bc.w1 * A.card / Fintype.card B) * Fintype.card B -
        R.bc.wp * (A ∩ privEdges net).card ≤ ∑ e ∈ Aᶜ, v e := by
  obtain ⟨-, -, -, -, -, -, -, -, hwok⟩ := recOK_facts hR
  obtain ⟨-, -, -, -, -, -, -, -, -, hw0, hw1, hwp, -⟩ := weightedOK_facts (hwok hwR)
  obtain ⟨-, -, hb0, -, -⟩ := hbox
  have hB : (R.b0 : ℝ) * Fintype.card B ≤ (branchBlocks net).card := by
    have := (le_div_iff₀ hs).1 hb0; simpa [bDen] using this
  have hΔ : 2 * (Fintype.card B : ℝ) - Fintype.card E ≤ R.rhi * Fintype.card B := by
    have := (div_le_iff₀ hs).1 hrhi; simpa [rDen] using this
  have hw0r : ((R.bc.w0 : ℚ) : ℝ) ≤ (((resConst R.sib).1 + (resConst R.sib).2.1 * R.b0 -
      (resConst R.sib).2.2.1 * R.rhi : ℚ) : ℝ) := by exact_mod_cast hw0
  have hw1r : (((resConst R.sib).2.2.2.1 : ℚ) : ℝ) ≤ R.bc.w1 := by exact_mod_cast hw1
  have hwpr : (((resConst R.sib).2.2.2.2 : ℚ) : ℝ) ≤ R.bc.wp := by exact_mod_cast hwp
  have ha : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ (A ∩ privEdges net).card := Nat.cast_nonneg _
  cases hsb : R.sib
  · obtain ⟨v, hv0, hvf, hvk⟩ := sibling_reserve0 net A hu0 hu1 κ hκ hcap
    refine ⟨v, hv0, hvf, ?_⟩
    simp only [hsb, resConst, Bool.false_eq_true, ite_false] at hw0r hw1r hwpr
    push_cast at hw0r hw1r hwpr
    simp only [resK, resKp] at hvk
    refine reserve_combine (C0 := 2 + 4 * (3/25) + 2 * (1488/14425)) (S8 := 0)
      (X := 7 + 34 * (3/25) + 23 * (1008/14725) + 35 * (1488/14425 - 1008/14725))
      (Y := 1 + 14 * (3/25) + 9 * (1008/14725) + 13 * (1488/14425 - 1008/14725))
      (Z := 2 - 4 * (3/25) - 2 * (1488/14425)) hs le_rfl (by norm_num) ha hp hB hΔ
      (by linarith) (by linarith) (by linarith) ?_
    linarith
  · obtain ⟨v, hv0, hvf, hvk⟩ := sibling_reserve net A hu0 hu1 κ hκ hcap
    refine ⟨v, hv0, hvf, ?_⟩
    simp only [hsb, resConst, ite_true] at hw0r hw1r hwpr
    push_cast at hw0r hw1r hwpr
    simp only [resK, resKp, resSig] at hvk
    refine reserve_combine (C0 := 2 + 4 * (3/25) + 2 * (1488/14425) - 2 * (18600/319081))
      (S8 := 8 * (18600/319081))
      (X := 7 + 34 * (3/25) + 23 * (1008/14725) + 35 * (1488/14425 - 1008/14725) +
        47 * (18600/319081))
      (Y := 1 + 14 * (3/25) + 9 * (1008/14725) + 13 * (1488/14425 - 1008/14725) +
        17 * (18600/319081))
      (Z := 2 - 4 * (3/25) - 2 * (1488/14425) - 6 * (18600/319081)) hs (by norm_num)
      (by norm_num) ha hp hB hΔ (by linarith) (by linarith) (by linarith) ?_
    linarith

/-- **A warm record covers its box.** -/
theorem warm_record {R : WRec} (hR : recOK R = true) (net : RedirectionIncidence E B)
    (hbox : InBox R net) (hrhi : rDen net ≤ R.rhi) (d j : ℕ) (hs : 48 ≤ Fintype.card B)
    (hds : 7 * Fintype.card B ≤ 2 * d + 2) (hj : 2 ≤ j) (hjs : j ≤ 2 * Fintype.card B)
    (u : ℝ) (hu0 : 49 / 50 ≤ u) (hu1 : u ≤ 1) :
    ∃ (P : Finset E) (K β α : ℕ → ℝ),
      (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧ β (j - 1) = 0 ∧ α (j - 1) = 0 ∧
      (∀ A : Finset E, A.card + 2 ≤ j →
        CreditStateC (topologyArray net (blockMu false net) u) P K β α j A) ∧
      ((1 - bankLoss d j) ^ j)⁻¹ * (uniformProduct K j 0 * Real.exp (-α 0)) ≤
        degreeProfile (paper1Target / Fintype.card B) j := by
  obtain ⟨-, hcells, -, hS0, -, -, htc, hpcs, hwok⟩ := recOK_facts hR
  set s : ℝ := (Fintype.card B : ℝ) with hsdef
  have hs48 : (48 : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast hs
  have hs0 : 0 < s := by linarith
  have hdsR : 7 * s ≤ 2 * (d : ℝ) + 2 := by rw [hsdef]; exact_mod_cast hds
  have hjsR : (j : ℝ) ≤ 2 * s := by rw [hsdef]; exact_mod_cast hjs
  have hex : ∀ a : ℕ, ∃ tc ∈ R.tcells, (tc.c.l : ℝ) ≤ min ((a : ℝ) / s) 2 ∧
      min ((a : ℝ) / s) 2 ≤ tc.c.h ∧
      (R.weighted = true → min ((a : ℝ) / s) 2 ≤ R.bc.L → tc.early = true) := fun a =>
    rec_cells hR _ (le_min (by positivity) (by norm_num)) (min_le_right _ _)
  choose tc htcm htcl htch htce using hex
  set K : ℕ → ℝ := fun a => s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s)) with hKdef
  have hz : ∀ a, a + 2 ≤ j → (a : ℝ) / s ≤ 2 - 2 / s ∧ min ((a : ℝ) / s) 2 = (a : ℝ) / s := by
    intro a ha
    have h1 : (a : ℝ) + 2 ≤ 2 * s := by
      have : (a : ℝ) + 2 ≤ j := by exact_mod_cast ha
      linarith
    have h2 : (a : ℝ) / s ≤ 2 - 2 / s := by
      rw [div_le_iff₀ hs0, sub_mul, div_mul_cancel₀ _ hs0.ne']; linarith
    have h3 : 2 / s > 0 := by positivity
    exact ⟨h2, min_eq_left (by linarith)⟩
  have hcl' : ∀ a, a + 2 ≤ j → ((tc a).c.l : ℝ) ≤ (a : ℝ) / s ∧ (a : ℝ) / s ≤ (tc a).c.h := by
    intro a ha
    have h1 := htcl a
    have h2 := htch a
    rw [(hz a ha).2] at h1 h2
    exact ⟨h1, h2⟩
  have hK1 : ∀ a, a + 2 ≤ j → 1 < K a := by
    intro a ha
    exact (cellGood_sound (rec_goodCell hR (htcm a)) _ (hcl' a ha).1 (hcl' a ha).2).2.1 s
      (by rw [hS0]; push_cast; linarith) (by rw [hS0]; norm_num) (hz a ha).1
  have hcap0 : ∀ A : Finset E, A.card + 2 ≤ j →
      Capacity (topologyArray net (blockMu false net) u) A (K A.card) := by
    intro A hA
    have h := tcell_capacity (htc _ (htcm A.card)) net hbox hs0 u (by linarith) hu1 A
      (hcl' _ hA).1 (hcl' _ hA).2 0 le_rfl (Or.inl rfl)
      (by have := hK1 _ hA; simp only [zero_mul, sub_zero]; exact lt_trans one_pos this)
    simpa using h
  have hKc : ∀ a < j - 1, 1 ≤ K a ∧ ∃ cl ∈ R.cert.cells, (cl.l : ℝ) ≤ a / s ∧
      (a : ℝ) / s ≤ cl.h ∧ K a ≤ s * (cl.α + cl.β * (a / s)) := fun a ha =>
    ⟨(hK1 a (by omega)).le, (tc a).c, by rw [hcells]; exact List.mem_map.2 ⟨_, htcm a, rfl⟩,
      (hcl' a (by omega)).1, (hcl' a (by omega)).2, le_rfl⟩
  by_cases hcase : R.weighted = true ∧ (1 / 4 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / s
  · obtain ⟨hwR, ht4⟩ := hcase
    obtain ⟨hbok, hL0, hL4, hv, hf, hw0, -, hk48, hwL, -, -, -, -⟩ := weightedOK_facts (hwok hwR)
    obtain ⟨-, -, -, hd, hτ, hτE, -, hw1, -, -, hE1, hwp, hE0, -⟩ := bonusOK_facts hbok
    obtain ⟨hφA, hφ0, hU⟩ := bonus_budget R.bc hbok
    have hL0r : (0 : ℝ) < R.bc.L := by exact_mod_cast hL0
    have hL4r : (R.bc.L : ℝ) < 1 / 4 := by
      have h : ((R.bc.L : ℚ) : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.2 hL4
      push_cast at h; exact h
    have hfr : (0 : ℝ) < R.bc.f := by exact_mod_cast hf
    have hw0r : (0 : ℝ) ≤ R.bc.w0 := by exact_mod_cast hw0
    have hw1r : (0 : ℝ) ≤ R.bc.w1 := by exact_mod_cast hw1
    have hwpr : (0 : ℝ) ≤ R.bc.wp := by exact_mod_cast hwp
    have hE0r : (0 : ℝ) ≤ R.bc.E := by exact_mod_cast hE0
    have hE1r : (R.bc.E : ℝ) ≤ 1 := by exact_mod_cast hE1
    have hk48r : (1 : ℝ) ≤ ((R.k : ℝ) - 2 * R.bc.E * R.bc.w0 - 2 * R.bc.f) * 48 := by
      exact_mod_cast hk48
    have hwLr : (0 : ℝ) ≤ R.bc.w0 - (R.bc.w1 + R.bc.wp) * R.bc.L := by exact_mod_cast hwL
    have hdA := stepT_anti R.bc.d0 R.bc.dc hd
    have hd0 := stepT_nonneg R.bc.d0 R.bc.dc hd
    have hτA := stepT_anti R.bc.τ0 R.bc.τc hτ
    have hτE' : ∀ z, 2 * (R.bc.wp : ℝ) * R.bc.E ≤ R.bc.τT z := by
      intro z
      have := stepT_ge _ R.bc.τ0 R.bc.τc hτE z
      push_cast at this
      exact this
    have hτ0 : ∀ z, 0 ≤ R.bc.τT z := fun z => le_trans (by positivity) (hτE' z)
    have hkpos : (0 : ℝ) < R.k := by nlinarith [mul_nonneg hE0r hw0r]
    -- the early depths
    set A₀ : ℕ := ⌊(R.bc.L : ℝ) * s⌋₊ with hA₀
    have hA0L : (A₀ : ℝ) ≤ R.bc.L * s := Nat.floor_le (by positivity)
    have hLA0 : (R.bc.L : ℝ) * s < A₀ + 1 := Nat.lt_floor_add_one _
    have hA0j : A₀ + 2 ≤ j := by
      have h1 : s / 4 ≤ ((j - 1 : ℕ) : ℝ) := by
        have := (le_div_iff₀ hs0).1 ht4; linarith
      have h2 : (A₀ : ℝ) < ((j - 1 : ℕ) : ℝ) := by nlinarith
      have h3 : A₀ < j - 1 := by exact_mod_cast h2
      omega
    have hzL : ∀ a ≤ A₀, (a : ℝ) / s ≤ R.bc.L := by
      intro a ha
      rw [div_le_iff₀ hs0]
      have : (a : ℝ) ≤ A₀ := by exact_mod_cast ha
      linarith
    have hearly : ∀ a ≤ A₀, (tc a).early = true := by
      intro a ha
      refine htce a hwR ?_
      rw [(hz a (by omega)).2]; exact hzL a ha
    have hzeq : ∀ a : ℕ, (a : ℝ) * s⁻¹ = a / s := fun a => (div_eq_mul_inv _ _).symm
    have hτl : ∀ a ≤ A₀, R.bc.τT ((a : ℝ) * s⁻¹) ≤
        ((stepQ R.bc.τ0 R.bc.τc (tc a).c.l : ℚ) : ℝ) := by
      intro a ha
      rw [hzeq, ← stepT_cast]
      exact hτA (hcl' a (by omega)).1
    have hdl : ∀ a ≤ A₀, R.bc.dT ((a : ℝ) * s⁻¹) ≤
        ((stepQ R.bc.d0 R.bc.dc (tc a).c.l : ℚ) : ℝ) := by
      intro a ha
      rw [hzeq, ← stepT_cast]
      exact hdA (hcl' a (by omega)).1
    have hline : ∀ a ≤ A₀, (R.k : ℝ) * s ≤ K a - R.bc.τT ((a : ℝ) * s⁻¹) * a := by
      intro a ha
      obtain ⟨-, -, -, -, hk1, hk2, -⟩ := tcell_early (htc _ (htcm a)) (hearly a ha)
      have hl := hcl' a (by omega)
      set τl : ℝ := ((stepQ R.bc.τ0 R.bc.τc (tc a).c.l : ℚ) : ℝ)
      have hk1r : (R.k : ℝ) + 0 * (tc a).c.l ≤ (tc a).c.α + ((tc a).c.β - τl) * (tc a).c.l := by
        have : ((R.k : ℚ) : ℝ) ≤ (((tc a).c.α + ((tc a).c.β - stepQ R.bc.τ0 R.bc.τc (tc a).c.l) *
          (tc a).c.l : ℚ) : ℝ) := by exact_mod_cast hk1
        push_cast at this; linarith
      have hk2r : (R.k : ℝ) + 0 * (tc a).c.h ≤ (tc a).c.α + ((tc a).c.β - τl) * (tc a).c.h := by
        have : ((R.k : ℚ) : ℝ) ≤ (((tc a).c.α + ((tc a).c.β - stepQ R.bc.τ0 R.bc.τc (tc a).c.l) *
          (tc a).c.h : ℚ) : ℝ) := by exact_mod_cast hk2
        push_cast at this; linarith
      have hkz := affine_between hk1r hk2r hl.1 hl.2
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      have hτa := mul_le_mul_of_nonneg_right (hτl a ha) ha0
      have e : s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s)) - τl * a =
          s * ((tc a).c.α + ((tc a).c.β - τl) * ((a : ℝ) / s)) := by field_simp; ring
      have hks := mul_le_mul_of_nonneg_left hkz hs0.le
      show (R.k : ℝ) * s ≤ s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s)) -
        R.bc.τT ((a : ℝ) * s⁻¹) * a
      have hks' : s * (R.k : ℝ) ≤ s * ((tc a).c.α + ((tc a).c.β - τl) * ((a : ℝ) / s)) := by
        have : (R.k : ℝ) + 0 * ((a : ℝ) / s) = R.k := by ring
        rw [this] at hks; exact hks
      linarith
    have hdK : ∀ a ≤ A₀, R.bc.dT ((a : ℝ) * s⁻¹) * K a ^ 2 ≤ s ^ 2 := by
      intro a ha
      obtain ⟨-, -, hp1, hp2, -, -, hdM⟩ := tcell_early (htc _ (htcm a)) (hearly a ha)
      have hl := hcl' a (by omega)
      have hp1r : (0 : ℝ) < (tc a).c.α + (tc a).c.β * (tc a).c.l := by exact_mod_cast hp1
      have hp2r : (0 : ℝ) < (tc a).c.α + (tc a).c.β * (tc a).c.h := by exact_mod_cast hp2
      have hdMr : ((stepQ R.bc.d0 R.bc.dc (tc a).c.l : ℚ) : ℝ) *
          max ((tc a).c.α + (tc a).c.β * (tc a).c.l : ℝ) ((tc a).c.α + (tc a).c.β * (tc a).c.h) ^ 2
          ≤ 1 := by
        have : ((stepQ R.bc.d0 R.bc.dc (tc a).c.l *
          max ((tc a).c.α + (tc a).c.β * (tc a).c.l) ((tc a).c.α + (tc a).c.β * (tc a).c.h) ^ 2 : ℚ)
          : ℝ) ≤ 1 := by exact_mod_cast hdM
        rw [Rat.cast_mul, Rat.cast_pow, qcast_max] at this
        push_cast at this; exact this
      obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max ((tc a).c.α + (tc a).c.β * (tc a).c.l : ℝ)
        ((tc a).c.α + (tc a).c.β * (tc a).c.h) := ⟨_, rfl⟩
      obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (tc a).c.α + (tc a).c.β * ((a : ℝ) / s) := ⟨_, rfl⟩
      rw [← hMdef] at hdMr
      have hmM : m ≤ M := by
        rw [hmdef, hMdef]; exact affine_upper (le_max_left _ _) (le_max_right _ _) hl.1 hl.2
      have hm0 : 0 < m := by
        have hmin := affine_between (I := min ((tc a).c.α + (tc a).c.β * (tc a).c.l : ℝ)
          ((tc a).c.α + (tc a).c.β * (tc a).c.h)) (sl := 0)
          (by simpa using min_le_left _ _) (by simpa using min_le_right _ _) hl.1 hl.2
        have : 0 < min ((tc a).c.α + (tc a).c.β * (tc a).c.l : ℝ)
          ((tc a).c.α + (tc a).c.β * (tc a).c.h) := lt_min hp1r hp2r
        rw [hmdef]; linarith
      have hdz := hdl a ha
      have hdz0 := hd0 ((a : ℝ) * s⁻¹)
      have hm2 : m ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hm0.le hmM 2
      have h1 : R.bc.dT ((a : ℝ) * s⁻¹) * m ^ 2 ≤ 1 := by
        calc R.bc.dT ((a : ℝ) * s⁻¹) * m ^ 2
            ≤ ((stepQ R.bc.d0 R.bc.dc (tc a).c.l : ℚ) : ℝ) * M ^ 2 :=
              mul_le_mul hdz hm2 (sq_nonneg _) (le_trans hdz0 hdz)
          _ ≤ 1 := hdMr
      rw [hmdef] at h1
      show R.bc.dT ((a : ℝ) * s⁻¹) * (s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s))) ^ 2 ≤ s ^ 2
      have : R.bc.dT ((a : ℝ) * s⁻¹) * (s * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s))) ^ 2 =
          s ^ 2 * (R.bc.dT ((a : ℝ) * s⁻¹) * ((tc a).c.α + (tc a).c.β * ((a : ℝ) / s)) ^ 2) := by
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      linarith
    have hRes : ∀ a ≤ A₀, 0 ≤ ((R.bc.w0 : ℝ) - R.bc.w1 * a / s) * s - R.bc.wp * a := by
      intro a ha
      have e : ((R.bc.w0 : ℝ) - R.bc.w1 * a / s) * s = R.bc.w0 * s - R.bc.w1 * a := by field_simp
      rw [e]
      have h1 : (a : ℝ) ≤ R.bc.L * s := le_trans (by exact_mod_cast ha) hA0L
      have h2 := mul_le_mul_of_nonneg_left h1 (add_nonneg hw1r hwpr)
      have h3 := mul_le_mul_of_nonneg_right hwLr hs0.le
      nlinarith
    have hpa : ∀ A : Finset E, ((A ∩ privEdges net).card : ℝ) ≤ A.card := fun A => by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hκ : ∀ A : Finset E, A.card ≤ A₀ →
        0 < K A.card - R.bc.τT ((A.card : ℝ) * s⁻¹) * (A ∩ privEdges net).card := by
      intro A hA
      have h1 := hline _ hA
      have h2 := mul_le_mul_of_nonneg_left (hpa A) (hτ0 ((A.card : ℝ) * s⁻¹))
      have h3 : 0 < (R.k : ℝ) * s := mul_pos hkpos hs0
      linarith
    have hcap : ∀ A : Finset E, A.card ≤ A₀ → Capacity (topologyArray net (blockMu false net) u) A
        (K A.card - R.bc.τT ((A.card : ℝ) * s⁻¹) * (A ∩ privEdges net).card) := by
      intro A hA
      exact tcell_capacity (htc _ (htcm A.card)) net hbox hs0 u (by linarith) hu1 A
        (hcl' _ (by omega)).1 (hcl' _ (by omega)).2 _ (hτ0 _) (Or.inr ⟨hearly _ hA, hτl _ hA⟩)
        (hκ A hA)
    have hst := weighted_statesC (topologyArray net (blockMu false net) u) (privEdges net) K
      (fun a => R.bc.τT ((a : ℝ) * s⁻¹)) (fun a => R.bc.dT ((a : ℝ) * s⁻¹)) j A₀ s
      R.bc.w0 R.bc.w1 R.bc.wp R.bc.f R.bc.E R.k R.bc.L (fun u => R.bc.τT u * R.bc.dT u)
      hs0 hfr hE0r hE1r hw0r hw1r hwpr
      (by nlinarith [mul_nonneg hE0r hw0r])
      (fun a ha => lt_trans one_pos (hK1 a (by omega)))
      (fun a _ => hτ0 _) (fun a _ => hτE' _) hline (fun a _ => hd0 _) hdK hRes hκ hcap
      (fun A hA => rec_reserve hR hwR net hbox hrhi hs0 u hu0 hu1 A _ (hκ A hA) (hcap A hA))
      (fun A _ hA => hK1 _ hA) (fun A _ hA => hcap0 A hA) hL0r.le hA0L hφA hφ0
      (fun a _ => by show _ ≤ R.bc.τT ((a : ℝ) / s) * R.bc.dT ((a : ℝ) / s); rw [hzeq])
      hU
    have hwz : ∀ i ≤ A₀, (0 : ℝ) ≤ R.bc.w0 - R.bc.w1 * i / s := by
      intro i hi
      have h1 : (i : ℝ) / s ≤ R.bc.L := hzL i hi
      have h2 := mul_le_mul_of_nonneg_left h1 hw1r
      have h3 : R.bc.w1 * (i : ℝ) / s = R.bc.w1 * ((i : ℝ) / s) := mul_div_assoc _ _ _
      nlinarith [mul_nonneg hwpr hL0r.le]
    have hαnn : 0 ≤ alphaSeq ((2 - (R.bc.E : ℝ)) * R.bc.f)
        (fun a => ((R.bc.w0 : ℝ) - R.bc.w1 * a / s) * R.bc.dT ((a : ℝ) * s⁻¹))
        (fun a => (R.bc.τT ((a : ℝ) * s⁻¹) - 2 * R.bc.wp * R.bc.E) * R.bc.dT ((a : ℝ) * s⁻¹))
        (j - 1) A₀ s 0 := by
      unfold alphaSeq
      refine Finset.sum_nonneg fun i hi => ?_
      have hiA : i ≤ A₀ := by have := Finset.mem_Ico.1 hi; omega
      have hβ := betaSeq_nonneg
        (fun a => (R.bc.τT ((a : ℝ) * s⁻¹) - 2 * R.bc.wp * R.bc.E) * R.bc.dT ((a : ℝ) * s⁻¹))
        (j - 1) A₀ s (fun k _ => mul_nonneg (by linarith [hτE' ((k : ℝ) * s⁻¹)]) (hd0 _)) (i + 1)
      have hc : 0 ≤ (2 - (R.bc.E : ℝ)) * R.bc.f := mul_nonneg (by linarith) hfr.le
      exact mul_nonneg (mul_nonneg hc (mul_nonneg (hwz i hiA) (hd0 _))) hβ
    have hsv : s⁻¹ ≤ (R.bc.v : ℝ) := by
      rw [hv]; push_cast; rw [one_div]; exact inv_anti₀ (by norm_num) hs48
    have hscal := rec_scalar hR s hs48 d j hdsR hj hjsR K hKc _ (fun pc hpc hl hh => by
      rcases piece_cases (hpcs pc hpc) with h0 | ⟨-, -, hA0, hA1, hB0, hB1⟩
      · obtain ⟨a0, a1, b0, b1⟩ := h0
        rw [a0, a1, b0, b1]
        simp only [Rat.cast_zero, zero_mul, sub_self, mul_zero, add_zero]
        exact mul_nonneg hαnn (one_div_nonneg.2 hs0.le)
      · rw [hA0, hA1, hB0, hB1, one_div, ← div_eq_mul_inv]
        exact bonus_cert_sound R.bc hbok s hs0 hsv j A₀ hA0j (by linarith)
          (by rw [← div_eq_mul_inv, div_le_iff₀ hs0]; exact hA0L)
          (by rw [← div_eq_mul_inv, le_div_iff₀ hs0]; exact hLA0.le))
    exact ⟨privEdges net, K,
      betaSeq (fun a => (R.bc.τT ((a : ℝ) * s⁻¹) - 2 * R.bc.wp * R.bc.E) *
        R.bc.dT ((a : ℝ) * s⁻¹)) (j - 1) A₀ s,
      alphaSeq ((2 - (R.bc.E : ℝ)) * R.bc.f)
        (fun a => ((R.bc.w0 : ℝ) - R.bc.w1 * a / s) * R.bc.dT ((a : ℝ) * s⁻¹))
        (fun a => (R.bc.τT ((a : ℝ) * s⁻¹) - 2 * R.bc.wp * R.bc.E) * R.bc.dT ((a : ℝ) * s⁻¹))
        (j - 1) A₀ s,
      fun a ha => (hK1 a ha).le, betaSeq_of_gt _ _ _ _ (by omega),
      alphaSeq_of_gt _ _ _ _ _ _ (by omega), hst, hscal⟩
  · refine ⟨∅, K, fun _ => 0, fun _ => 0, fun a ha => (hK1 a ha).le, rfl, rfl, ?_, ?_⟩
    · intro A hA
      refine ⟨hK1 _ hA, le_rfl, K A.card, K A.card, 0, fun _ => 0, by linarith [hK1 _ hA],
        hcap0 A hA, le_rfl, zero_le_one, fun _ => le_rfl, ?_, hK1 _ hA, le_rfl, by simp, by simp,
        by simp [curvedGain]⟩
      intro e _
      simp [privInd]
    · have := rec_scalar hR s hs48 d j hdsR hj hjsR K hKc 0 (fun pc hpc hl hh => by
        rcases piece_cases (hpcs pc hpc) with h0 | ⟨hw, hl4, -⟩
        · obtain ⟨a0, a1, b0, b1⟩ := h0
          rw [a0, a1, b0, b1]; simp
        · exfalso; apply hcase; refine ⟨hw, le_trans ?_ hl⟩
          have h := (Rat.cast_le (K := ℝ)).2 hl4; push_cast at h; exact h)
      simpa using this

end PoissonReserve.Paper1
