module

public import PoissonReserve.Paper1.LocalCatalogue

/-!
# P3: a successful check gives the local inequalities
-/

@[expose] public section


namespace PoissonReserve.Paper1

variable {o : Bool}

theorem potR_nonneg (s : ℕ) : ∀ (K : List (ℕ × ℕ)) (z : ℝ), (∀ p ∈ K.head?, (p.1 : ℝ) ≤ z) →
    0 ≤ potR s K z
  | [], _, _ => by simp [potR]
  | [(a, u)], z, h => by
    have : (a : ℝ) ≤ z := by simpa using h
    have h1 : (0 : ℝ) ≤ z - a := by linarith
    simp only [potR]; positivity
  | (a, u) :: (b, v) :: R, z, h => by
    have h0 : (a : ℝ) ≤ z := by simpa using h
    simp only [potR]
    split_ifs with hb
    · have e1 : (0 : ℝ) ≤ z - a := by linarith
      have e2 : (0 : ℝ) ≤ b - z := by linarith
      rcases e1.eq_or_lt with e | e
      · rw [← e, mul_zero, add_zero]; positivity
      · have : (0 : ℝ) < b - a := by linarith
        have e3 : (u : ℝ) + ((v : ℝ) - u) / ((b : ℝ) - a) * (z - a) =
          (u * (b - z) + v * (z - a)) / (b - a) := by field_simp; ring
        rw [e3]; positivity
    · exact potR_nonneg s _ z (by simpa using (not_le.1 hb).le)

/-- Real prices from integers in units `1/D²`. -/
noncomputable def PriceR.real (π : PriceR ℤ) (D : ℕ) : PriceR ℝ :=
  let f : ℤ → ℝ := fun a => a / (D : ℝ) ^ 2
  ⟨f π.d, f π.u, f π.p, f π.v0, f π.v1, f π.w, f π.qh, f π.vB, f π.t⟩

theorem bud_real (π : PriceR ℤ) (D k l ks o os r : ℕ) (a b : ℤ) (a' b' : ℝ)
    (ha : a' = a / (D : ℝ) ^ 2) (hb : b' = b / (D : ℝ) ^ 2) :
    (π.real D).bud k l ks o os a' b' r = (π.bud k l ks o os a b r : ℤ) / (D : ℝ) ^ 2 := by
  subst ha hb
  simp only [PriceR.bud, PriceR.real]
  push_cast; ring

theorem fl_real (π : PriceR ℤ) (D : ℕ) (p : Option Bool) :
    (π.real D).fl p = (π.fl p : ℤ) / (D : ℝ) ^ 2 := by
  rcases p with _ | b
  · simp [PriceR.fl]
  · cases b <;> simp [PriceR.fl, PriceR.lab, PriceR.real]

theorem buds_real (π : PriceR ℤ) (D : ℕ) (c : Cfg) (b : ℝ) (hb : b ∈ c.buds (π.real D)) :
    ∃ a ∈ c.buds π, b = (a : ℤ) / (D : ℝ) ^ 2 := by
  have z0 : (((0 : ℕ) : ℝ)) = (((0 : ℕ) : ℤ) : ℝ) / (D : ℝ) ^ 2 := by simp
  have f2 : ∀ p q, (π.real D).fl p + (π.real D).fl q = ((π.fl p + π.fl q : ℤ) : ℝ) / (D : ℝ) ^ 2 :=
    fun p q => by rw [fl_real, fl_real]; push_cast; ring
  have add : ∀ (x y : ℝ) (a b : ℤ), x = a / (D : ℝ) ^ 2 → y = b / (D : ℝ) ^ 2 →
      x + y = ((a + b : ℤ) : ℝ) / (D : ℝ) ^ 2 := fun x y a b h1 h2 => by
    rw [h1, h2]; push_cast; ring
  have v0 : (π.real D).v0 = (π.v0 : ℝ) / (D : ℝ) ^ 2 := rfl
  have v1 : (π.real D).v1 = (π.v1 : ℝ) / (D : ℝ) ^ 2 := rfl
  have iv : ∀ i : ℕ, (i : ℝ) * (π.real D).v0 = (((i : ℤ) * π.v0 : ℤ) : ℝ) / (D : ℝ) ^ 2 :=
    fun i => by rw [v0]; push_cast; ring
  rcases c with _ | p | ⟨p, q⟩ | ⟨p, q⟩ | ⟨t, p⟩ | ⟨t, p⟩ | ⟨p, q⟩ | p | ⟨t, u⟩ | ⟨t, p⟩ |
    ⟨pe, pf, x, w⟩
  · simp only [Cfg.buds, List.mem_flatMap, List.mem_map] at hb ⊢
    obtain ⟨k, hk, l, hl, ks, hs, i, hi, rfl⟩ := hb
    exact ⟨_, ⟨k, hk, l, hl, ks, hs, i, hi, rfl⟩, bud_real π D _ _ _ _ _ _ _ _ _ _ (iv i) z0⟩
  · simp only [Cfg.buds, List.mem_flatMap, List.mem_map] at hb ⊢
    obtain ⟨k, hk, l, hl, ks, hs, rfl⟩ := hb
    exact ⟨_, ⟨k, hk, l, hl, ks, hs, rfl⟩, bud_real π D _ _ _ _ _ _ _ _ _ _ z0 (fl_real π D p)⟩
  · simp only [Cfg.buds, List.mem_singleton, exists_eq_left] at hb ⊢
    rw [hb]; exact bud_real π D _ _ _ _ _ _ _ _ _ _ z0 (f2 p q)
  · simp only [Cfg.buds, List.mem_singleton, exists_eq_left] at hb ⊢
    rw [hb]; exact bud_real π D _ _ _ _ _ _ _ _ _ _ z0 (f2 p q)
  · simp only [Cfg.buds, List.mem_singleton, exists_eq_left] at hb ⊢
    rw [hb]; exact bud_real π D _ _ _ _ _ _ _ _ _ _ v0 (fl_real π D p)
  · simp only [Cfg.buds, List.mem_singleton, exists_eq_left] at hb ⊢
    rw [hb]; exact bud_real π D _ _ _ _ _ _ _ _ _ _ v1 (fl_real π D p)
  · simp only [Cfg.buds, List.mem_singleton, exists_eq_left] at hb ⊢
    rw [hb]; exact bud_real π D _ _ _ _ _ _ _ _ _ _ v0 (f2 p q)
  · simp only [Cfg.buds, List.mem_singleton, exists_eq_left] at hb ⊢
    rw [hb]; exact bud_real π D _ _ _ _ _ _ _ _ _ _ (iv 2) (fl_real π D p)
  · simp only [Cfg.buds, List.mem_singleton, exists_eq_left] at hb ⊢
    rw [hb]
    rcases u with u | u <;>
      exact add _ _ _ _ (bud_real π D _ _ _ _ _ _ _ _ _ _ z0 z0)
        (bud_real π D _ _ _ _ _ _ _ _ _ _ z0 z0)
  · simp only [Cfg.buds, List.mem_singleton, exists_eq_left] at hb ⊢
    rw [hb]
    exact add _ _ _ _ (bud_real π D _ _ _ _ _ _ _ _ _ _ z0 z0)
        (bud_real π D _ _ _ _ _ _ _ _ _ _ z0 (fl_real π D p))
  · simp only [Cfg.buds, List.mem_singleton, exists_eq_left] at hb ⊢
    rw [hb]
    rcases x with x | x <;> rcases w with w | w <;>
      exact add _ _ _ _
        (bud_real π D _ _ _ _ _ _ _ _ _ _ z0 (by first | exact z0 | exact fl_real π D _))
        (bud_real π D _ _ _ _ _ _ _ _ _ _ z0 (by first | exact z0 | exact fl_real π D _))

theorem ShapeBound.mono {H : Bool → ℝ → ℝ} {S : Shape} {W W' : ℝ} (h : ShapeBound H S W)
    (hW : W ≤ W') : ShapeBound H S W' := fun y1 y2 y3 y4 z a b c d e f =>
  (h y1 y2 y3 y4 z a b c d e f).trans hW

/-- **Soundness of the certificates.** -/
theorem localOk_of_row (x : ℚ) (R : RowN) (C : ℕ) (P : List (PriceR ℤ)) (Ts : List Tree)
    (Vs : List ℕ) (hT : tableOk o x Ts = true) (h : rowOk o x R C P Ts Vs = true) (π : PriceR ℤ)
    (hπ : π ∈ P) : LocalOk o x R.H (π.real R.D) := by
  simp only [rowOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hR, hC⟩, hV⟩, hall⟩ := h
  simp only [tableOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hT
  have hR' := hR
  simp only [RowN.ok, Bool.and_eq_true, decide_eq_true_eq] at hR'
  have hD : (0 : ℝ) < R.D := by exact_mod_cast hR'.1.1
  have head : ∀ b (z : ℝ), 0 ≤ z → ∀ p ∈ (R.pot b).knots.head?, (p.1 : ℝ) ≤ R.D * z := by
    intro b z hz q hq
    have hP : (R.pot b).ok R.D = true := by cases b <;> simp [RowN.pot, hR']
    simp only [PotN.ok, Bool.and_eq_true] at hP
    cases hK : (R.pot b).knots with
    | nil => simp [hK] at hq
    | cons a as =>
      rw [hK] at hq hP
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      have h0 : a.1 = 0 := by simpa using hP.1
      rw [← hq, h0]; simpa using mul_nonneg hD.le hz
  refine ⟨fun b z hz => div_nonneg (potR_nonneg _ _ _ (head b z hz)) (by positivity),
    C / (R.D : ℝ) ^ 2, fun z hz => ?_, fun c b hb => ?_⟩
  · have h1 := below_spec _ _ _ _ _ _ _ hC (R.D * z) (head false z hz)
    push_cast at h1
    simp only [RowN.H, RowN.pot, Bool.false_eq_true, ite_false]
    rw [← add_div, le_div_iff₀ (by positivity)]
    clear hall hT hV
    rw [mul_pow] at h1
    linarith
  · clear hC
    obtain ⟨a, ha, rfl⟩ := buds_real π R.D c b hb
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 (mem_allCfg c)
    have hiT : i < Ts.length := by rw [hT.1]; exact hi
    have hiV : i < Vs.length := by rw [hV]; exact hi
    have m1 : (c, Ts[i]) ∈ allCfg.zip Ts := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi, hiT], by simp [hci]⟩
    have m2 : (c, Ts[i], Vs[i]) ∈ allCfg.zip (Ts.zip Vs) := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi, hiT, hiV], by simp [hci]⟩
    obtain ⟨p1, p2⟩ := hall _ m2
    have h2 := shape_sound R hR _ _ (hT.2 _ m1) _ p2
    have h3 := p1 π hπ a ha
    refine h2.mono ?_
    have h4 : ((Vs[i] : ℝ) + (c.offset C : ℕ)) ≤ a := by exact_mod_cast h3
    have hk : (c.offset C : ℝ) / (R.D : ℝ) ^ 2 = c.offR (C / (R.D : ℝ) ^ 2) := by
      cases c <;> simp [Cfg.offset, Cfg.offR]; ring
    rw [← hk, ← sub_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith

end PoissonReserve.Paper1
