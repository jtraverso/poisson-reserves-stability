module

public import PoissonReserve.Paper1.LocalCatalogue

/-!
# P3: the certified inequalities, one lemma per shape
-/

@[expose] public section


namespace PoissonReserve.Paper1.LocalOk

open PoissonReserve.Paper1

variable {o : Bool} {x : ℚ} {H : Bool → ℝ → ℝ} {π : PriceR ℝ}

/-- Value of a port of the catalogue. -/
noncomputable abbrev pv (H : Bool → ℝ → ℝ) (p : Option Bool) (y : ℝ) : ℝ := portVal H (.free p) y

theorem pin_zero (H : Bool → ℝ → ℝ) : portVal H .pin 0 = 0 := by simp [portVal]

theorem none_zero (H : Bool → ℝ → ℝ) (y : ℝ) : portVal H (.free none) y = 0 := rfl

theorem zero (h : LocalOk o x H π) (k l ks i : ℕ) (hk : k < 3) (hl : l < 4 - k) (hs : ks < k + 1)
    (hi : i < 4 - k - l) : 0 ≤ π.bud k l ks 0 0 (i * π.v0) 0 0 := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp .zero (π.bud k l ks 0 0 (i * π.v0) ((0 : ℕ) : ℝ) 0) (by
    simp only [Cfg.buds, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨k, hk, l, hl, ks, hs, i, hi, rfl⟩)
    0 0 0 0 0 le_rfl le_rfl le_rfl le_rfl le_rfl (fun _ => rfl)
  simpa [Cfg.shape, Cfg.form, form0, Form4.quad, portVal, inVal, Cfg.offR] using h1

theorem one (h : LocalOk o x H π) (p : Option Bool) (k l ks : ℕ) (hk : k < 2) (hl : l < 3 - k)
    (hs : ks < k + 1) (y : ℝ) (hy : 0 ≤ y) :
    2 * y - y ^ 2 + pv H p y ≤ π.bud k l ks 1 (sz p) 0 (π.fl p) 0 := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp (.one p) (π.bud k l ks 1 (sz p) ((0 : ℕ) : ℝ) (π.fl p) 0) (by
    simp only [Cfg.buds, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨k, hk, l, hl, ks, hs, rfl⟩)
    y 0 0 0 0 hy le_rfl le_rfl le_rfl le_rfl (fun _ => rfl)
  simp [Cfg.shape, Cfg.form, form0, Form4.quad, inVal, Cfg.offR] at h1
  simp only [pin_zero, pv] at h1 ⊢
  linarith

theorem two (h : LocalOk o x H π) (p q : Option Bool) (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    2 * y + 2 * z - y ^ 2 - z ^ 2 + y * z + pv H p y + pv H q z ≤
      π.bud 0 0 0 2 (sz p + sz q) 0 (π.fl p + π.fl q) 0 := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp (.two p q) _ (List.mem_singleton.2 rfl) y z 0 0 0 hy hz le_rfl le_rfl le_rfl
    (fun _ => rfl)
  simp [Cfg.shape, Cfg.form, form0, Form4.quad, inVal, Cfg.offR] at h1
  simp only [pin_zero, pv] at h1 ⊢
  linarith

theorem twoB (h : LocalOk o x H π) (p q : Option Bool) (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    2 * y + 2 * z - y ^ 2 - z ^ 2 + 2 * (cOO o x (sz p + sz q) : ℝ) * (y * z) + pv H p y + pv H q z ≤
      π.bud 0 1 0 2 (sz p + sz q) 0 (π.fl p + π.fl q) 0 := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp (.twoB p q) _ (List.mem_singleton.2 rfl) y z 0 0 0 hy hz le_rfl le_rfl le_rfl
    (fun _ => rfl)
  simp [Cfg.shape, Cfg.form, form0, Form4.quad, inVal, Cfg.offR] at h1
  simp only [pin_zero, pv] at h1 ⊢
  linarith

theorem oneT (h : LocalOk o x H π) (t : Bool) (p : Option Bool) (y z : ℝ) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    2 * y - y ^ 2 + 2 * (cT x t : ℝ) * (y * z) + pv H p y - H false z ≤
      π.bud 0 t.toNat 0 1 (sz p) π.v0 (π.fl p) 0 := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp (.oneT t p) _ (List.mem_singleton.2 rfl) y 0 0 0 z hy le_rfl le_rfl le_rfl hz
    (fun h => by simp [Cfg.shape] at h)
  simp [Cfg.shape, Cfg.form, form0, Form4.quad, inVal, Cfg.offR] at h1
  simp only [pin_zero, pv] at h1 ⊢
  linarith

theorem oneC (h : LocalOk o x H π) (s : Bool) (p : Option Bool) (y z : ℝ) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    2 * y - y ^ 2 + 2 * (cOI o x (s.toNat + sz p) : ℝ) * (y * z) + pv H p y - H true z ≤
      π.bud 1 0 s.toNat 1 (sz p) π.v1 (π.fl p) 0 := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp (.oneC s p) _ (List.mem_singleton.2 rfl) y 0 0 0 z hy le_rfl le_rfl le_rfl hz
    (fun h => by simp [Cfg.shape] at h)
  simp [Cfg.shape, Cfg.form, form0, Form4.quad, inVal, Cfg.offR] at h1
  simp only [pin_zero, pv] at h1 ⊢
  linarith

theorem twoA (h : LocalOk o x H π) (p q : Option Bool) (y y' z : ℝ) (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hz : 0 ≤ z) :
    2 * y + 2 * y' - y ^ 2 - y' ^ 2 + y * y' + 2 * (cA o x (sz p + sz q) : ℝ) * ((y + y') * z) +
        pv H p y + pv H q y' - H false z ≤
      π.bud 0 0 0 2 (sz p + sz q) π.v0 (π.fl p + π.fl q) 0 := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp (.twoA p q) _ (List.mem_singleton.2 rfl) y y' 0 0 z hy hy' le_rfl le_rfl hz
    (fun h => by simp [Cfg.shape] at h)
  simp [Cfg.shape, Cfg.form, form0, Form4.quad, inVal, Cfg.offR] at h1
  simp only [pin_zero, pv] at h1 ⊢
  linarith

theorem oii (h : LocalOk o x H π) (p : Option Bool) (y z z' : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hz' : 0 ≤ z') :
    2 * y - 2/3 * y ^ 2 + pv H p y + z ^ 2 / 12 + z' ^ 2 / 12 - H false z - H false z' ≤
      π.bud 0 0 0 1 (sz p) (2 * π.v0) (π.fl p) 0 := by
  obtain ⟨C, hC, hp⟩ := h.pays
  have h1 := hp (.oii p) _ (List.mem_singleton.2 rfl) y 0 0 0 0 hy le_rfl le_rfl le_rfl le_rfl
    (fun _ => rfl)
  simp [Cfg.shape, Cfg.form, form0, Form4.quad, inVal, Cfg.offR] at h1
  simp only [pin_zero, pv] at h1 ⊢
  have := hC z hz
  have := hC z' hz'
  linarith

/-- Budget of the second member of a transit pair. -/
noncomputable def trBud (π : PriceR ℝ) : Tr → ℝ
  | .T t => π.bud 0 t.toNat 0 1 1 0 0 0
  | .C s => π.bud 1 0 s.toNat 1 1 0 0 0

theorem tt (h : LocalOk o x H π) (t : Bool) (u : Tr) (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    2 * y + 2 * z - y ^ 2 - z ^ 2 + 2 * (par (cT x t) (u.coef o x) : ℝ) * (y * z) ≤
      π.bud 0 t.toNat 0 1 1 0 0 0 + trBud π u := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp (.tt t u) _ (List.mem_singleton.2 rfl) y z 0 0 0 hy hz le_rfl le_rfl le_rfl
    (fun _ => rfl)
  rcases u with u | u <;>
  · simp [Cfg.shape, Cfg.form, form0, Form4.quad, inVal, Cfg.offR, portVal] at h1
    simp only [trBud]
    linarith

theorem at_ (h : LocalOk o x H π) (t : Bool) (p : Option Bool) (y z w : ℝ) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    2 * y + 2 * z + 2 * w - y ^ 2 - z ^ 2 - w ^ 2 +
        2 * (par (cA o x (1 + sz p)) (cT x t) : ℝ) * (y * z) + 2 * (cA o x (1 + sz p) : ℝ) * (y * w) +
        z * w + pv H p w ≤
      π.bud 0 t.toNat 0 1 1 0 0 0 + π.bud 0 0 0 2 (1 + sz p) 0 (π.fl p) 0 := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp (.at t p) _ (List.mem_singleton.2 rfl) y z w 0 0 hy hz hw le_rfl le_rfl
    (fun _ => rfl)
  simp [Cfg.shape, Cfg.form, form0, Form4.quad, inVal, Cfg.offR] at h1
  simp only [none_zero, pin_zero, pv] at h1 ⊢
  linarith

/-- Budget of one member of a reciprocal pair. -/
noncomputable def qqBud (π : PriceR ℝ) (pe pf : Bool) (a : Ext) : ℝ :=
  π.bud (pe.toNat + a.pinned.toNat) pf.toNat (pe.toNat + if a.pinned then a.size else 0)
    ((!pe).toNat + (!a.pinned).toNat) ((!pe).toNat + if a.pinned then 0 else a.size)
    0 (match a with | .pin _ => 0 | .free p => π.fl p) 1

theorem qq (h : LocalOk o x H π) (pe pf : Bool) (a b : Ext) (y1 y2 y3 y4 : ℝ) (h1 : 0 ≤ y1)
    (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) (h4 : 0 ≤ y4) :
    ((Cfg.qq pe pf a b).form o x).quad y1 y2 y3 y4 0 + 2 * (y1 + y2 + y3 + y4) +
      (portVal H (freeIf pe) y1 + portVal H (freeIf pf) y2 + portVal H a.port y3 +
        portVal H b.port y4) ≤ qqBud π pe pf a + qqBud π pf pe b := by
  obtain ⟨C, -, hp⟩ := h.pays
  have h1 := hp (.qq pe pf a b) _ (List.mem_singleton.2 rfl) y1 y2 y3 y4 0 h1 h2 h3 h4 le_rfl
    (fun _ => rfl)
  rcases a with a | a <;> rcases b with b | b <;>
  · simp only [Cfg.shape, inVal, Cfg.offR, sub_zero, Nat.cast_zero] at h1
    exact h1

end PoissonReserve.Paper1.LocalOk
