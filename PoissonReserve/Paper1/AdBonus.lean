module

public import PoissonReserve.Paper1.BonusIntegral

/-!
# The root bonus of the adaptive reader, evaluated exactly

The adaptive reader (09172–091755) spends at depth `a` the increment `e(a/s)` of `β` and the
weight `h(a/s) = (w₀ - w₁ a/s) H(a/s)` of `α`, where `e` and `H` are step functions fixed by the
record.  The certificate takes `e` and `H` nonincreasing (the reader may always lower them), so
`bonus_lower` (with `c = 1`) gives

`α₀ / s ≥ ∫₀ᴸ (t - z) e(z) (F(z) - x h(max 0 (z - v))) dz`,   `F(z) = ∫₀ᶻ h`.

On each segment between consecutive breakpoints `e` is constant and `F`, `h(max 0 (z - v))` are
polynomials (`ABonus.segData`).  `ABonus.bonus_sound`: if the checker accepts, then
`(A₀ t - A₁) + x (B₁ - B₀ t) ≤ α₀ / s` for every `s ≥ 1/v`, `t ≥ L`.
-/

@[expose] public section


noncomputable section
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1

structure ABonus where
  (L v w0 w1 : ℚ)
  (H0 : ℚ) (Hc : List (ℚ × ℚ))
  (e0 : ℚ) (ec : List (ℚ × ℚ))
  (bps : List ℚ)
  (A0 A1 B0 B1 : ℚ)

namespace ABonus
variable (bc : ABonus)

def HT : ℝ → ℝ := stepT bc.H0 bc.Hc
def eR : ℝ → ℝ := stepT bc.e0 bc.ec
def hR (z : ℝ) : ℝ := (bc.w0 - bc.w1 * z) * bc.HT z
def FR (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, bc.hR u
def hhR (z : ℝ) : ℝ := bc.hR (max 0 (z - bc.v))

def segHp (a b : ℚ) : List ℚ :=
  let dm := stepQ bc.H0 bc.Hc ((a + b) / 2)
  [bc.w0 * dm, -(bc.w1 * dm)]

def segData : ℚ → List ℚ → List SegData
  | Fa, a :: b :: rest =>
    let m := (a + b) / 2
    let Hp := segHp bc a b
    let Fp := addP [Fa - evQ (antiP Hp) a] (antiP Hp)
    let em := stepQ bc.e0 bc.ec m
    let Hh := if b ≤ bc.v then [bc.w0 * stepQ bc.H0 bc.Hc 0] else
      [(bc.w0 + bc.w1 * bc.v) * stepQ bc.H0 bc.Hc (m - bc.v),
        -(bc.w1 * stepQ bc.H0 bc.Hc (m - bc.v))]
    ⟨a, b, Fp, em, Hh, 0⟩ :: segData (Fa + integQ Hp a b) (b :: rest)
  | _, _ => []

def bpsOK : List ℚ → Bool
  | a :: b :: rest => decide (a < b) && noCut a b bc.Hc && noCut a b bc.ec &&
      (decide (b ≤ bc.v) || (decide (bc.v ≤ a) && noCut (a - bc.v) (b - bc.v) bc.Hc)) &&
      bpsOK (b :: rest)
  | [_] => true
  | [] => false

theorem HT_integrable (h : decNN bc.H0 bc.Hc = true) (a b : ℝ) :
    IntervalIntegrable bc.HT volume a b := stepT_intervalIntegrable _ _ h a b

theorem hR_integrable (h : decNN bc.H0 bc.Hc = true) (a b : ℝ) :
    IntervalIntegrable bc.hR volume a b := by
  have hc : ContinuousOn (fun z : ℝ => (bc.w0 : ℝ) - bc.w1 * z) (uIcc a b) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  exact (bc.HT_integrable h a b).continuousOn_mul hc

theorem hR_on (a b : ℚ) (hab : a < b) (hn : noCut a b bc.Hc = true) :
    ∀ z ∈ Ioo (a : ℝ) b, bc.hR z = evalP (segHp bc a b) z := by
  intro z hz
  simp only [hR, HT, segHp, evalP]
  rw [stepT_mid bc.H0 bc.Hc a b hab hn z hz]
  push_cast; ring

/-- Invariant: on each segment of `segData Fa (a :: rest)`, if `Fa = F(a)` then `F = Fp`. -/
theorem segData_F (hd : decNN bc.H0 bc.Hc = true) :
    ∀ (bps : List ℚ) (Fa : ℚ), bpsOK bc bps = true →
      (∀ a ∈ bps.head?, (Fa : ℝ) = bc.FR a) →
      ∀ sd ∈ segData bc Fa bps, ∀ z ∈ Icc (sd.a : ℝ) sd.b, bc.FR z = evalP sd.Fp z
  | [], _, _, _ => by simp [segData]
  | [_], _, _, _ => by simp [segData]
  | a :: b :: rest, Fa, hok, hFa => by
    simp only [bpsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hab, hnd⟩, _⟩, _⟩, hrest⟩ := hok
    have hFa' : (Fa : ℝ) = bc.FR a := hFa a (by simp)
    have habR : (a : ℝ) < b := by exact_mod_cast hab
    have hFz : ∀ z ∈ Icc (a : ℝ) b, bc.FR z =
        Fa + (evalP (antiP (segHp bc a b)) z - evalP (antiP (segHp bc a b)) a) := by
      intro z hz
      have hsplit : bc.FR z = bc.FR a + ∫ u in (a : ℝ)..z, bc.hR u := by
        unfold ABonus.FR
        rw [integral_add_adjacent_intervals (bc.hR_integrable hd 0 a) (bc.hR_integrable hd a z)]
      have hcong : ∫ u in (a : ℝ)..z, bc.hR u = ∫ u in (a : ℝ)..z, evalP (segHp bc a b) u :=
        integral_congr_Ioo_of_le hz.1 fun u hu =>
          bc.hR_on a b hab hnd u ⟨hu.1, lt_of_lt_of_le hu.2 hz.2⟩
      rw [hsplit, hcong, integral_evalP, hFa']
    intro sd hsd z hz
    simp only [segData, List.mem_cons] at hsd
    rcases hsd with hsd | hsd
    · subst hsd
      simp only at hz ⊢
      rw [hFz z hz]
      simp only [evalP_addP, evalP, mul_zero, add_zero]
      rw [Rat.cast_sub, evQ_cast]; ring
    · refine segData_F hd (b :: rest) _ hrest ?_ sd hsd z hz
      intro b' hb'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
      subst hb'
      rw [hFz b ⟨habR.le, le_rfl⟩]
      push_cast
      rw [integQ_cast, integral_evalP]

theorem segData_chain (P : SegData → List ℚ) :
    ∀ (bps : List ℚ) (Fa a0 : ℚ), bpsOK bc bps = true → bps.head? = some a0 →
      segsOK a0 ((segData bc Fa bps).map fun sd => (sd.a, sd.b, P sd)) = true ∧
      segsEnd a0 ((segData bc Fa bps).map fun sd => (sd.a, sd.b, P sd)) = bpsLast bps
  | [], _, _, h, _ => by simp [bpsOK] at h
  | [a], _, a0, _, h => by
    simp at h; subst h; simp [segData, segsOK, segsEnd, bpsLast]
  | a :: b :: rest, Fa, a0, hok, hh => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hok' := hok
    simp only [bpsOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨⟨⟨hab, _⟩, _⟩, _⟩, hrest⟩ := hok'
    obtain ⟨h1, h2⟩ := segData_chain P (b :: rest) _ b hrest rfl
    simp only [segData, List.map_cons, segsOK, segsEnd, bpsLast]
    refine ⟨?_, h2⟩
    simp [hab.le, h1]

/-- Facts holding on each segment. -/
theorem segData_on :
    ∀ (bps : List ℚ) (Fa : ℚ), bpsOK bc bps = true → ∀ sd ∈ segData bc Fa bps,
      ∀ z ∈ Ioo (sd.a : ℝ) sd.b, bc.eR z = sd.em ∧ bc.hhR z = evalP sd.Hh z
  | [], _, _ => by simp [segData]
  | [_], _, _ => by simp [segData]
  | a :: b :: rest, Fa, hok => by
    simp only [bpsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hab, hnd⟩, hne⟩, hv⟩, hrest⟩ := hok
    intro sd hsd z hz
    simp only [segData, List.mem_cons] at hsd
    rcases hsd with hsd | hsd
    · subst hsd
      simp only at hz ⊢
      refine ⟨?_, ?_⟩
      · simp only [ABonus.eR]; rw [stepT_mid bc.e0 bc.ec a b hab hne z hz]
      · split_ifs with hbv
        · have hbvR : (b : ℝ) ≤ bc.v := by exact_mod_cast hbv
          have hmax : max 0 (z - bc.v) = 0 := max_eq_left (by linarith [hz.2])
          simp only [ABonus.hhR, ABonus.hR, ABonus.HT, hmax, evalP]
          rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp, stepT_cast]; push_cast; ring
        · simp only [hbv, decide_false, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hv
          obtain ⟨hva, hnv⟩ := hv
          have hvaR : (bc.v : ℝ) ≤ a := by exact_mod_cast hva
          have hzv : z - bc.v ∈ Ioo ((a - bc.v : ℚ) : ℝ) ((b - bc.v : ℚ) : ℝ) := by
            push_cast; constructor <;> linarith [hz.1, hz.2]
          have hmax : max 0 (z - bc.v) = z - bc.v := max_eq_right (by linarith [hz.1])
          have hab' : a - bc.v < b - bc.v := by linarith
          have hd' := stepT_mid bc.H0 bc.Hc (a - bc.v) (b - bc.v) hab' hnv _ hzv
          have hm : (a - bc.v + (b - bc.v)) / 2 = (a + b) / 2 - bc.v := by ring
          rw [hm] at hd'
          simp only [ABonus.hhR, ABonus.hR, ABonus.HT, hmax, hd', evalP]
          push_cast; ring
    · exact segData_on (b :: rest) _ hrest sd hsd z hz

/-! ## The checker and its soundness -/

def integ1 : ℚ :=
  segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, scaleP sd.em sd.Fp))
def integ2 : ℚ :=
  segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, mulP [0, 1] (scaleP sd.em sd.Fp)))
def integ3 : ℚ :=
  segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, scaleP sd.em sd.Hh))
def integ4 : ℚ :=
  segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, mulP [0, 1] (scaleP sd.em sd.Hh)))

def ok : Bool :=
  decide (bc.bps.head? = some 0) && decide (bpsLast bc.bps = bc.L) && bpsOK bc bc.bps &&
  decNN bc.H0 bc.Hc && decNN bc.e0 bc.ec &&
  decide (0 ≤ bc.L) && decide (0 ≤ bc.w1) && decide (0 ≤ bc.w0 - bc.w1 * bc.L) &&
  decide (bc.A0 ≤ integ1 bc) && decide (integ2 bc ≤ bc.A1) &&
  decide (integ3 bc ≤ bc.B0) && decide (bc.B1 ≤ integ4 bc)

theorem ok_facts {bc : ABonus} (h : bc.ok = true) :
    bc.bps.head? = some 0 ∧ bpsLast bc.bps = bc.L ∧ bpsOK bc bc.bps = true ∧
    decNN bc.H0 bc.Hc = true ∧ decNN bc.e0 bc.ec = true ∧
    0 ≤ bc.L ∧ 0 ≤ bc.w1 ∧ 0 ≤ bc.w0 - bc.w1 * bc.L ∧
    bc.A0 ≤ integ1 bc ∧ integ2 bc ≤ bc.A1 ∧ integ3 bc ≤ bc.B0 ∧ bc.B1 ≤ integ4 bc := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

theorem segData_integral (hok : bc.ok = true) (P : SegData → List ℚ)
    (g : ℝ → ℝ) (hg : ∀ sd ∈ segData bc 0 bc.bps, ∀ z ∈ Ioo (sd.a : ℝ) sd.b, g z = evalP (P sd) z) :
    IntervalIntegrable g volume 0 bc.L ∧
      ∫ z in (0 : ℝ)..bc.L, g z = segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, P sd)) := by
  obtain ⟨hh, hlast, hbps, -⟩ := ok_facts hok
  obtain ⟨h1, h2⟩ := segData_chain bc P bc.bps 0 0 hbps hh
  have hg' : ∀ σ ∈ (segData bc 0 bc.bps).map (fun sd => ((sd.a, sd.b, P sd) : Seg)),
      ∀ z ∈ Ioo (σ.1 : ℝ) σ.2.1, g z = evalP σ.2.2 z := by
    intro σ hσ z hz
    obtain ⟨sd, hsd, rfl⟩ := List.mem_map.1 hσ
    exact hg sd hsd z hz
  have := integral_segs g _ 0 h1 hg'
  rw [h2, hlast] at this
  simpa using this

theorem FR_on (hok : bc.ok = true) :
    ∀ sd ∈ segData bc 0 bc.bps, ∀ z ∈ Ioo (sd.a : ℝ) sd.b, bc.FR z = evalP sd.Fp z := by
  obtain ⟨hh, -, hbps, hd, -⟩ := ok_facts hok
  intro sd hsd z hz
  refine segData_F bc hd bc.bps 0 hbps ?_ sd hsd z ⟨hz.1.le, hz.2.le⟩
  intro a ha
  rw [hh] at ha
  simp only [Option.mem_def, Option.some.injEq] at ha
  subst ha
  simp [ABonus.FR]

theorem integral_value (hok : bc.ok = true) (t x : ℝ) :
    IntervalIntegrable (fun z => (t - z) * bc.eR z * (bc.FR z - x * bc.hhR z)) volume 0 bc.L ∧
    ∫ z in (0 : ℝ)..bc.L, (t - z) * bc.eR z * (bc.FR z - x * bc.hhR z) =
      t * integ1 bc - integ2 bc - x * t * integ3 bc + x * integ4 bc := by
  obtain ⟨-, -, hbps, -⟩ := ok_facts hok
  have hon := segData_on bc bc.bps 0 hbps
  have hF := FR_on bc hok
  obtain ⟨i1, v1⟩ := segData_integral bc hok (fun sd => scaleP sd.em sd.Fp)
    (fun z => bc.eR z * bc.FR z) (fun sd hsd z hz => by
      rw [(hon sd hsd z hz).1, hF sd hsd z hz, evalP_scaleP])
  obtain ⟨i2, v2⟩ := segData_integral bc hok (fun sd => mulP [0, 1] (scaleP sd.em sd.Fp))
    (fun z => z * (bc.eR z * bc.FR z)) (fun sd hsd z hz => by
      rw [(hon sd hsd z hz).1, hF sd hsd z hz, evalP_mulP, evalP_scaleP]; simp [evalP])
  obtain ⟨i3, v3⟩ := segData_integral bc hok (fun sd => scaleP sd.em sd.Hh)
    (fun z => bc.eR z * bc.hhR z) (fun sd hsd z hz => by
      rw [(hon sd hsd z hz).1, (hon sd hsd z hz).2, evalP_scaleP])
  obtain ⟨i4, v4⟩ := segData_integral bc hok (fun sd => mulP [0, 1] (scaleP sd.em sd.Hh))
    (fun z => z * (bc.eR z * bc.hhR z)) (fun sd hsd z hz => by
      rw [(hon sd hsd z hz).1, (hon sd hsd z hz).2, evalP_mulP, evalP_scaleP]; simp [evalP])
  have e : (fun z => (t - z) * bc.eR z * (bc.FR z - x * bc.hhR z)) =
      fun z => ((t * (bc.eR z * bc.FR z) - z * (bc.eR z * bc.FR z)) -
        (x * t) * (bc.eR z * bc.hhR z)) + x * (z * (bc.eR z * bc.hhR z)) := by
    funext z; ring
  have j1 := (i1.const_mul t).sub i2
  have j2 := j1.sub (i3.const_mul (x * t))
  have j3 := j2.add (i4.const_mul x)
  rw [e]
  refine ⟨j3, ?_⟩
  rw [integral_add j2 (i4.const_mul x), integral_sub j1 (i3.const_mul (x * t)),
    integral_sub (i1.const_mul t) i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    v1, v2, v3, v4]
  simp only [integ1, integ2, integ3, integ4]

/-- **Soundness of the adaptive bonus certificate.** -/
theorem bonus_sound (hok : bc.ok = true) (s : ℝ) (hs : 0 < s)
    (hsv : s⁻¹ ≤ bc.v) (j A₀ : ℕ) (hj : A₀ + 2 ≤ j)
    (hLt : (bc.L : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / s)
    (hAL : (A₀ : ℝ) * s⁻¹ ≤ bc.L) (hLA : (bc.L : ℝ) ≤ ((A₀ : ℝ) + 1) * s⁻¹) :
    ((bc.A0 : ℝ) * (((j - 1 : ℕ) : ℝ) / s) - bc.A1) +
        s⁻¹ * (bc.B1 - bc.B0 * (((j - 1 : ℕ) : ℝ) / s)) ≤
      alphaSeq 1 (fun a => bc.HT (a * s⁻¹) * (bc.w0 - bc.w1 * a / s))
        (fun a => bc.eR (a * s⁻¹)) (j - 1) A₀ s 0 / s := by
  obtain ⟨-, -, -, hd, he, hL, hw1, hw0L, hA0, hA1, hB0, hB1⟩ := ok_facts hok
  set t : ℝ := ((j - 1 : ℕ) : ℝ) / s with htdef
  set x : ℝ := s⁻¹ with hxdef
  have hx : 0 ≤ x := inv_nonneg.2 hs.le
  have ht : 0 ≤ t := by positivity
  obtain ⟨hint, hval⟩ := integral_value bc hok t x
  have hdA := stepT_anti bc.H0 bc.Hc hd
  have hd0 := stepT_nonneg bc.H0 bc.Hc hd
  have heA := stepT_anti bc.e0 bc.ec he
  have he0 := stepT_nonneg bc.e0 bc.ec he
  have hw1r : (0 : ℝ) ≤ bc.w1 := by exact_mod_cast hw1
  have hw0Lr : (0 : ℝ) ≤ bc.w0 - bc.w1 * bc.L := by exact_mod_cast hw0L
  have hh : AntitoneOn bc.hR (Icc 0 bc.L) := by
    refine antitoneOn_mul_nonneg ?_ (hdA.antitoneOn _) ?_ (fun u _ => hd0 u)
    · intro a _ b _ hab; nlinarith
    · intro u hu; nlinarith [hu.2]
  have hh0 : ∀ u ∈ Icc (0 : ℝ) bc.L, 0 ≤ bc.hR u := fun u hu =>
    mul_nonneg (by nlinarith [hu.2]) (hd0 u)
  have hbl := bonus_lower
    (alphaSeq 1 (fun a => bc.HT (a * s⁻¹) * (bc.w0 - bc.w1 * a / s)) (fun a => bc.eR (a * s⁻¹))
      (j - 1) A₀ s)
    (betaSeq (fun a => bc.eR (a * s⁻¹)) (j - 1) A₀ s) bc.eR bc.hR (j - 1) A₀ s 1 bc.L bc.v hs
    zero_le_one (by omega) hsv hLt hAL hLA (heA.antitoneOn _) hh (fun u _ => he0 u) hh0 hint
    (betaSeq_of_gt _ _ _ _ le_rfl) (fun k hk => betaSeq_succ _ _ _ _ hk)
    (alphaSeq_of_gt _ _ _ _ _ _ le_rfl)
    (fun a ha => by
      rw [alphaSeq_succ _ _ _ _ _ _ ha]
      simp only [ABonus.hR, div_eq_mul_inv]
      ring)
  have hval' : ∫ z in (0 : ℝ)..bc.L, (((j - 1 : ℕ) : ℝ) / s - z) * bc.eR z *
      ((∫ u in (0 : ℝ)..z, bc.hR u) - s⁻¹ * bc.hR (max 0 (z - bc.v))) =
      t * integ1 bc - integ2 bc - x * t * integ3 bc + x * integ4 bc := hval
  rw [one_mul, hval'] at hbl
  have hA0' : (bc.A0 : ℝ) ≤ integ1 bc := by exact_mod_cast hA0
  have hA1' : (integ2 bc : ℝ) ≤ bc.A1 := by exact_mod_cast hA1
  have hB0' : (integ3 bc : ℝ) ≤ bc.B0 := by exact_mod_cast hB0
  have hB1' : (bc.B1 : ℝ) ≤ integ4 bc := by exact_mod_cast hB1
  refine le_trans ?_ hbl
  have k1 := mul_le_mul_of_nonneg_right hA0' ht
  have k2 := mul_le_mul_of_nonneg_left hB1' hx
  have k3 := mul_le_mul_of_nonneg_left hB0' (mul_nonneg hx ht)
  nlinarith [k1, k2, k3, hA1']

end ABonus

end PoissonReserve.Paper1
