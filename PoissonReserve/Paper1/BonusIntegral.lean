module

public import PoissonReserve.Paper1.StepFun
public import PoissonReserve.Paper1.WeightedSchedule

/-!
# The bonus integral of a weighted record, evaluated exactly

A weighted record fixes step functions `d` (bound on the squared inverse capacity) and `τ`
(private credit), the reserve `w₀ - w₁ z`, and `f, E, v = 1/S₀`. With `e = (τ - 2 w_p E) d`,
`h = (w₀ - w₁ z) d`, `F(z) = ∫₀ᶻ h`, the root bonus satisfies (`weighted_bonus`)

`α₀ / s ≥ (2 - E) f ∫₀ᴸ (t - z) e(z) (F(z) - x h(max 0 (z - v))) dz`.

On each segment between consecutive breakpoints `e` is constant and `F`, `h(max 0 (z - v))` are
polynomials; `segData` computes them in `ℚ`. `bonus_cert_sound`: if the checker accepts, then
`(A₀ t - A₁) + x (B₁ - B₀ t) ≤ α₀ / s` for every `s ≥ 1/v` and `t ≥ L`.
-/

@[expose] public section


noncomputable section
open MeasureTheory Set intervalIntegral
namespace PoissonReserve.Paper1

structure BonusCert where
  (L v w0 w1 wp f E : ℚ)
  (d0 : ℚ) (dc : List (ℚ × ℚ))
  (τ0 : ℚ) (τc : List (ℚ × ℚ))
  (bps : List ℚ)
  (A0 A1 B0 B1 : ℚ)

namespace BonusCert
variable (bc : BonusCert)

def dT : ℝ → ℝ := stepT bc.d0 bc.dc
def τT : ℝ → ℝ := stepT bc.τ0 bc.τc
def eR (z : ℝ) : ℝ := (bc.τT z - 2 * bc.wp * bc.E) * bc.dT z
def hR (z : ℝ) : ℝ := (bc.w0 - bc.w1 * z) * bc.dT z
def FR (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, bc.hR u
def hhR (z : ℝ) : ℝ := bc.hR (max 0 (z - bc.v))

end BonusCert

/-- Data of one segment: `F`, `h(max 0 (z - v))` as polynomials, `e` and `τ d` as constants. -/
structure SegData where
  (a b : ℚ) (Fp : List ℚ) (em : ℚ) (Hh : List ℚ) (phi : ℚ)

def evQ : List ℚ → ℚ → ℚ := integQ.evalQ'

def segHp (bc : BonusCert) (a b : ℚ) : List ℚ :=
  let dm := stepQ bc.d0 bc.dc ((a + b) / 2)
  [bc.w0 * dm, -(bc.w1 * dm)]

def segData (bc : BonusCert) : ℚ → List ℚ → List SegData
  | Fa, a :: b :: rest =>
    let m := (a + b) / 2
    let dm := stepQ bc.d0 bc.dc m
    let Hp := segHp bc a b
    let Fp := addP [Fa - evQ (antiP Hp) a] (antiP Hp)
    let em := (stepQ bc.τ0 bc.τc m - 2 * bc.wp * bc.E) * dm
    let Hh := if b ≤ bc.v then [bc.w0 * stepQ bc.d0 bc.dc 0] else
      [(bc.w0 + bc.w1 * bc.v) * stepQ bc.d0 bc.dc (m - bc.v),
        -(bc.w1 * stepQ bc.d0 bc.dc (m - bc.v))]
    ⟨a, b, Fp, em, Hh, stepQ bc.τ0 bc.τc m * dm⟩ :: segData bc (Fa + integQ Hp a b) (b :: rest)
  | _, _ => []

/-- Checks on the breakpoints. -/
def bpsOK (bc : BonusCert) : List ℚ → Bool
  | a :: b :: rest => decide (a < b) && noCut a b bc.dc && noCut a b bc.τc &&
      (decide (b ≤ bc.v) || (decide (bc.v ≤ a) && noCut (a - bc.v) (b - bc.v) bc.dc)) &&
      bpsOK bc (b :: rest)
  | [_] => true
  | [] => false

def bpsLast : List ℚ → ℚ
  | [] => 0
  | [a] => a
  | _ :: b :: rest => bpsLast (b :: rest)

theorem evQ_cast (p : List ℚ) (x : ℚ) : ((evQ p x : ℚ) : ℝ) = evalP p x := evalQ'_cast p x

/-! ## `F` on each segment -/

namespace BonusCert
variable (bc : BonusCert)

theorem dT_integrable (h : decNN bc.d0 bc.dc = true) (a b : ℝ) :
    IntervalIntegrable bc.dT volume a b := stepT_intervalIntegrable _ _ h a b

theorem hR_integrable (h : decNN bc.d0 bc.dc = true) (a b : ℝ) :
    IntervalIntegrable bc.hR volume a b := by
  have hc : ContinuousOn (fun z : ℝ => (bc.w0 : ℝ) - bc.w1 * z) (uIcc a b) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  exact (bc.dT_integrable h a b).continuousOn_mul hc

theorem hR_on (a b : ℚ) (hab : a < b) (hn : noCut a b bc.dc = true) :
    ∀ z ∈ Ioo (a : ℝ) b, bc.hR z = evalP (segHp bc a b) z := by
  intro z hz
  simp only [hR, dT, segHp, evalP]
  rw [stepT_mid bc.d0 bc.dc a b hab hn z hz]
  push_cast; ring

end BonusCert

/-- Invariant: on each segment of `segData Fa (a :: rest)`, if `Fa = F(a)` then `F = Fp`. -/
theorem segData_F (bc : BonusCert) (hd : decNN bc.d0 bc.dc = true) :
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
    -- F on [a, b]
    have hFz : ∀ z ∈ Icc (a : ℝ) b, bc.FR z =
        Fa + (evalP (antiP (segHp bc a b)) z - evalP (antiP (segHp bc a b)) a) := by
      intro z hz
      have hsplit : bc.FR z = bc.FR a + ∫ u in (a : ℝ)..z, bc.hR u := by
        unfold BonusCert.FR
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
    · refine segData_F bc hd (b :: rest) _ hrest ?_ sd hsd z hz
      intro b' hb'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
      subst hb'
      rw [hFz b ⟨habR.le, le_rfl⟩]
      push_cast
      rw [integQ_cast, integral_evalP]

/-! ## Chains and integrands -/

theorem segData_chain (bc : BonusCert) (P : SegData → List ℚ) :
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
    obtain ⟨h1, h2⟩ := segData_chain bc P (b :: rest) _ b hrest rfl
    simp only [segData, List.map_cons, segsOK, segsEnd, bpsLast]
    refine ⟨?_, h2⟩
    simp [hab.le, h1]

/-- Facts holding on each segment. -/
theorem segData_on (bc : BonusCert) :
    ∀ (bps : List ℚ) (Fa : ℚ), bpsOK bc bps = true → ∀ sd ∈ segData bc Fa bps,
      ∀ z ∈ Ioo (sd.a : ℝ) sd.b, bc.eR z = sd.em ∧ bc.hhR z = evalP sd.Hh z ∧
        bc.τT z * bc.dT z = sd.phi
  | [], _, _ => by simp [segData]
  | [_], _, _ => by simp [segData]
  | a :: b :: rest, Fa, hok => by
    simp only [bpsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hab, hnd⟩, hnt⟩, hv⟩, hrest⟩ := hok
    intro sd hsd z hz
    simp only [segData, List.mem_cons] at hsd
    rcases hsd with hsd | hsd
    · subst hsd
      simp only at hz ⊢
      have hd := stepT_mid bc.d0 bc.dc a b hab hnd z hz
      have ht := stepT_mid bc.τ0 bc.τc a b hab hnt z hz
      refine ⟨?_, ?_, ?_⟩
      · simp only [BonusCert.eR, BonusCert.τT, BonusCert.dT, ht, hd]; push_cast; ring
      · split_ifs with hbv
        · have hbvR : (b : ℝ) ≤ bc.v := by exact_mod_cast hbv
          have hmax : max 0 (z - bc.v) = 0 := max_eq_left (by linarith [hz.2])
          simp only [BonusCert.hhR, BonusCert.hR, BonusCert.dT, hmax, evalP]
          rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp, stepT_cast]; push_cast; ring
        · simp only [hbv, decide_false, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hv
          obtain ⟨hva, hnv⟩ := hv
          have hvaR : (bc.v : ℝ) ≤ a := by exact_mod_cast hva
          have hzv : z - bc.v ∈ Ioo ((a - bc.v : ℚ) : ℝ) ((b - bc.v : ℚ) : ℝ) := by
            push_cast; constructor <;> linarith [hz.1, hz.2]
          have hmax : max 0 (z - bc.v) = z - bc.v := max_eq_right (by linarith [hz.1])
          have hab' : a - bc.v < b - bc.v := by linarith
          have hd' := stepT_mid bc.d0 bc.dc (a - bc.v) (b - bc.v) hab' hnv _ hzv
          have hm : (a - bc.v + (b - bc.v)) / 2 = (a + b) / 2 - bc.v := by ring
          rw [hm] at hd'
          simp only [BonusCert.hhR, BonusCert.hR, BonusCert.dT, hmax, hd', evalP]
          push_cast; ring
      · simp only [BonusCert.τT, BonusCert.dT, ht, hd]; push_cast; ring
    · exact segData_on bc (b :: rest) _ hrest sd hsd z hz

/-! ## The checker and its soundness -/

def allGe (x : ℚ) : ℚ → List (ℚ × ℚ) → Bool
  | v, rest => decide (x ≤ v) && rest.all fun p => decide (x ≤ p.2)

theorem stepT_ge (x : ℚ) : ∀ (v : ℚ) (rest : List (ℚ × ℚ)), allGe x v rest = true →
    ∀ z, (x : ℝ) ≤ stepT v rest z
  | v, [], h, z => by
    unfold allGe at h
    rw [Bool.and_eq_true] at h
    have := of_decide_eq_true h.1
    simp only [stepT]; exact_mod_cast this
  | v, (c, w) :: rest, h, z => by
    unfold allGe at h
    rw [Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at h
    have h1 := of_decide_eq_true h.1
    have h2 := of_decide_eq_true h.2.1
    simp only [stepT]
    split_ifs
    · exact_mod_cast h1
    · refine stepT_ge x w rest ?_ z
      unfold allGe; rw [Bool.and_eq_true]; exact ⟨decide_eq_true h2, h.2.2⟩

def integ1 (bc : BonusCert) : ℚ :=
  segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, scaleP sd.em sd.Fp))
def integ2 (bc : BonusCert) : ℚ :=
  segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, mulP [0, 1] (scaleP sd.em sd.Fp)))
def integ3 (bc : BonusCert) : ℚ :=
  segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, scaleP sd.em sd.Hh))
def integ4 (bc : BonusCert) : ℚ :=
  segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, mulP [0, 1] (scaleP sd.em sd.Hh)))
def integ5 (bc : BonusCert) : ℚ :=
  segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, [sd.phi]))

def bonusOK (bc : BonusCert) : Bool :=
  decide (bc.bps.head? = some 0) && decide (bpsLast bc.bps = bc.L) && bpsOK bc bc.bps &&
  decNN bc.d0 bc.dc && decNN bc.τ0 bc.τc && allGe (2 * bc.wp * bc.E) bc.τ0 bc.τc &&
  decide (0 ≤ bc.L) && decide (0 ≤ bc.w1) && decide (0 ≤ bc.w0 - bc.w1 * bc.L) &&
  decide (0 ≤ bc.f) && decide (bc.E ≤ 1) && decide (0 ≤ bc.wp) && decide (0 ≤ bc.E) &&
  decide (bc.A0 ≤ (2 - bc.E) * bc.f * integ1 bc) &&
  decide ((2 - bc.E) * bc.f * integ2 bc ≤ bc.A1) &&
  decide ((2 - bc.E) * bc.f * integ3 bc ≤ bc.B0) &&
  decide (bc.B1 ≤ (2 - bc.E) * bc.f * integ4 bc) &&
  decide (bc.f * integ5 bc ≤ bc.E)

theorem bonusOK_facts {bc : BonusCert} (h : bonusOK bc = true) :
    bc.bps.head? = some 0 ∧ bpsLast bc.bps = bc.L ∧ bpsOK bc bc.bps = true ∧
    decNN bc.d0 bc.dc = true ∧ decNN bc.τ0 bc.τc = true ∧
    allGe (2 * bc.wp * bc.E) bc.τ0 bc.τc = true ∧
    0 ≤ bc.L ∧ 0 ≤ bc.w1 ∧ 0 ≤ bc.w0 - bc.w1 * bc.L ∧ 0 ≤ bc.f ∧ bc.E ≤ 1 ∧ 0 ≤ bc.wp ∧
    0 ≤ bc.E ∧ bc.A0 ≤ (2 - bc.E) * bc.f * integ1 bc ∧ (2 - bc.E) * bc.f * integ2 bc ≤ bc.A1 ∧
    (2 - bc.E) * bc.f * integ3 bc ≤ bc.B0 ∧ bc.B1 ≤ (2 - bc.E) * bc.f * integ4 bc ∧
    bc.f * integ5 bc ≤ bc.E := by
  simp only [bonusOK, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

/-- Integral of a function equal to the segment polynomials, over `[0, L]`. -/
theorem segData_integral (bc : BonusCert) (hok : bonusOK bc = true) (P : SegData → List ℚ)
    (g : ℝ → ℝ) (hg : ∀ sd ∈ segData bc 0 bc.bps, ∀ z ∈ Ioo (sd.a : ℝ) sd.b, g z = evalP (P sd) z) :
    IntervalIntegrable g volume 0 bc.L ∧
      ∫ z in (0 : ℝ)..bc.L, g z = segSum ((segData bc 0 bc.bps).map fun sd => (sd.a, sd.b, P sd)) := by
  obtain ⟨hh, hlast, hbps, -⟩ := bonusOK_facts hok
  obtain ⟨h1, h2⟩ := segData_chain bc P bc.bps 0 0 hbps hh
  have hg' : ∀ σ ∈ (segData bc 0 bc.bps).map (fun sd => ((sd.a, sd.b, P sd) : Seg)),
      ∀ z ∈ Ioo (σ.1 : ℝ) σ.2.1, g z = evalP σ.2.2 z := by
    intro σ hσ z hz
    obtain ⟨sd, hsd, rfl⟩ := List.mem_map.1 hσ
    exact hg sd hsd z hz
  have := integral_segs g _ 0 h1 hg'
  rw [h2, hlast] at this
  simpa using this

theorem FR_on (bc : BonusCert) (hok : bonusOK bc = true) :
    ∀ sd ∈ segData bc 0 bc.bps, ∀ z ∈ Ioo (sd.a : ℝ) sd.b, bc.FR z = evalP sd.Fp z := by
  obtain ⟨hh, -, hbps, hd, -⟩ := bonusOK_facts hok
  intro sd hsd z hz
  refine segData_F bc hd bc.bps 0 hbps ?_ sd hsd z ⟨hz.1.le, hz.2.le⟩
  intro a ha
  rw [hh] at ha
  simp only [Option.mem_def, Option.some.injEq] at ha
  subst ha
  simp [BonusCert.FR]

theorem bonus_integral_value (bc : BonusCert) (hok : bonusOK bc = true) (t x : ℝ) :
    IntervalIntegrable (fun z => (t - z) * bc.eR z * (bc.FR z - x * bc.hhR z)) volume 0 bc.L ∧
    ∫ z in (0 : ℝ)..bc.L, (t - z) * bc.eR z * (bc.FR z - x * bc.hhR z) =
      t * integ1 bc - integ2 bc - x * t * integ3 bc + x * integ4 bc := by
  obtain ⟨-, -, hbps, -⟩ := bonusOK_facts hok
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
      rw [(hon sd hsd z hz).1, (hon sd hsd z hz).2.1, evalP_scaleP])
  obtain ⟨i4, v4⟩ := segData_integral bc hok (fun sd => mulP [0, 1] (scaleP sd.em sd.Hh))
    (fun z => z * (bc.eR z * bc.hhR z)) (fun sd hsd z hz => by
      rw [(hon sd hsd z hz).1, (hon sd hsd z hz).2.1, evalP_mulP, evalP_scaleP]; simp [evalP])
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

theorem antitoneOn_mul_nonneg {f g : ℝ → ℝ} {S : Set ℝ} (hf : AntitoneOn f S)
    (hg : AntitoneOn g S) (hf0 : ∀ u ∈ S, 0 ≤ f u) (hg0 : ∀ u ∈ S, 0 ≤ g u) :
    AntitoneOn (fun u => f u * g u) S := by
  intro a ha b hb hab
  exact mul_le_mul (hf ha hb hab) (hg ha hb hab) (hg0 b hb) (hf0 a ha)

/-- **Soundness of the bonus certificate.** -/
theorem bonus_cert_sound (bc : BonusCert) (hok : bonusOK bc = true) (s : ℝ) (hs : 0 < s)
    (hsv : s⁻¹ ≤ bc.v) (j A₀ : ℕ) (hj : A₀ + 2 ≤ j)
    (hLt : (bc.L : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / s)
    (hAL : (A₀ : ℝ) * s⁻¹ ≤ bc.L) (hLA : (bc.L : ℝ) ≤ ((A₀ : ℝ) + 1) * s⁻¹) :
    ((bc.A0 : ℝ) * (((j - 1 : ℕ) : ℝ) / s) - bc.A1) +
        s⁻¹ * (bc.B1 - bc.B0 * (((j - 1 : ℕ) : ℝ) / s)) ≤
      alphaSeq ((2 - bc.E) * bc.f) (fun a => (bc.w0 - bc.w1 * a / s) * bc.dT (a * s⁻¹))
        (fun a => (bc.τT (a * s⁻¹) - 2 * bc.wp * bc.E) * bc.dT (a * s⁻¹)) (j - 1) A₀ s 0 / s := by
  obtain ⟨-, -, -, hd, hτ, hτE, hL, hw1, hw0L, hf, hE1, hwp, hE0, hA0, hA1, hB0, hB1, -⟩ :=
    bonusOK_facts hok
  set t : ℝ := ((j - 1 : ℕ) : ℝ) / s with htdef
  set x : ℝ := s⁻¹ with hxdef
  have hx : 0 ≤ x := inv_nonneg.2 hs.le
  have ht : 0 ≤ t := by positivity
  obtain ⟨hint, hval⟩ := bonus_integral_value bc hok t x
  have hdA := stepT_anti bc.d0 bc.dc hd
  have hd0 := stepT_nonneg bc.d0 bc.dc hd
  have hτA := stepT_anti bc.τ0 bc.τc hτ
  have hτ0 := stepT_ge _ bc.τ0 bc.τc hτE
  have hE1' : (bc.E : ℝ) ≤ 2 := by have : bc.E ≤ 1 := hE1; exact_mod_cast (by linarith : bc.E ≤ 2)
  have he : AntitoneOn (fun u => (bc.τT u - 2 * bc.wp * bc.E) * bc.dT u) (Icc 0 bc.L) := by
    refine antitoneOn_mul_nonneg ?_ (hdA.antitoneOn _) ?_ (fun u _ => hd0 u)
    · intro a _ b _ hab; have := hτA hab; simp only [BonusCert.τT] at *; linarith
    · intro u _; have := hτ0 u; simp only [BonusCert.τT]; push_cast at this ⊢; linarith
  have hh : AntitoneOn (fun u => (bc.w0 - bc.w1 * u) * bc.dT u) (Icc 0 bc.L) := by
    refine antitoneOn_mul_nonneg ?_ (hdA.antitoneOn _) ?_ (fun u _ => hd0 u)
    · intro a _ b _ hab
      have : (0 : ℝ) ≤ bc.w1 := by exact_mod_cast hw1
      nlinarith
    · intro u hu
      have h1 : (0 : ℝ) ≤ bc.w0 - bc.w1 * bc.L := by exact_mod_cast hw0L
      have : (0 : ℝ) ≤ bc.w1 := by exact_mod_cast hw1
      nlinarith [hu.2]
  have he0 : ∀ u ∈ Icc (0 : ℝ) bc.L, 0 ≤ (bc.τT u - 2 * bc.wp * bc.E) * bc.dT u := by
    intro u _
    have := hτ0 u; push_cast at this
    exact mul_nonneg (by simp only [BonusCert.τT] at *; linarith) (hd0 u)
  have hh0 : ∀ u ∈ Icc (0 : ℝ) bc.L, 0 ≤ (bc.w0 - bc.w1 * u) * bc.dT u := by
    intro u hu
    have h1 : (0 : ℝ) ≤ bc.w0 - bc.w1 * bc.L := by exact_mod_cast hw0L
    have : (0 : ℝ) ≤ bc.w1 := by exact_mod_cast hw1
    exact mul_nonneg (by nlinarith [hu.2]) (hd0 u)
  have hWB := weighted_bonus bc.τT bc.dT j A₀ hj s bc.w0 bc.w1 bc.wp bc.f bc.E bc.L bc.v hs
    (by exact_mod_cast hf) hE1' hsv hLt hAL hLA he hh he0 hh0 hint
  have hval' : ∫ z in (0 : ℝ)..bc.L, (((j - 1 : ℕ) : ℝ) / s - z) *
      ((bc.τT z - 2 * bc.wp * bc.E) * bc.dT z) *
      ((∫ u in (0 : ℝ)..z, (bc.w0 - bc.w1 * u) * bc.dT u) -
        s⁻¹ * ((bc.w0 - bc.w1 * max 0 (z - bc.v)) * bc.dT (max 0 (z - bc.v)))) =
      t * integ1 bc - integ2 bc - x * t * integ3 bc + x * integ4 bc := hval
  rw [hval'] at hWB
  have hc : (0 : ℝ) ≤ (2 - bc.E) * bc.f := by
    have : (0 : ℝ) ≤ bc.f := by exact_mod_cast hf
    exact mul_nonneg (by linarith) this
  have hA0' : (bc.A0 : ℝ) ≤ (2 - bc.E) * bc.f * integ1 bc := by exact_mod_cast hA0
  have hA1' : (2 - bc.E) * bc.f * (integ2 bc : ℝ) ≤ bc.A1 := by exact_mod_cast hA1
  have hB0' : (2 - bc.E) * bc.f * (integ3 bc : ℝ) ≤ bc.B0 := by exact_mod_cast hB0
  have hB1' : (bc.B1 : ℝ) ≤ (2 - bc.E) * bc.f * integ4 bc := by exact_mod_cast hB1
  refine le_trans ?_ hWB
  have k1 := mul_le_mul_of_nonneg_right hA0' ht
  have k2 := mul_le_mul_of_nonneg_left hB1' hx
  have k3 := mul_le_mul_of_nonneg_left hB0' (mul_nonneg hx ht)
  nlinarith [k1, k2, k3, hA1']

/-- **The budget of the schedule**: `τ d` is nonincreasing and nonnegative on `[0,L]` and
`f ∫₀ᴸ τ d ≤ E`. -/
theorem bonus_budget (bc : BonusCert) (hok : bonusOK bc = true) :
    AntitoneOn (fun u => bc.τT u * bc.dT u) (Icc 0 bc.L) ∧
    (∀ u ∈ Icc (0 : ℝ) bc.L, 0 ≤ bc.τT u * bc.dT u) ∧
    (bc.f : ℝ) * ∫ u in (0 : ℝ)..bc.L, bc.τT u * bc.dT u ≤ bc.E := by
  obtain ⟨-, -, hbps, hd, hτ, hτE, -, -, -, -, -, hwp, hE0, -, -, -, -, h5⟩ := bonusOK_facts hok
  have hdA := stepT_anti bc.d0 bc.dc hd
  have hd0 := stepT_nonneg bc.d0 bc.dc hd
  have hτA := stepT_anti bc.τ0 bc.τc hτ
  have hτ0 := stepT_ge _ bc.τ0 bc.τc hτE
  have hτ0' : ∀ u, 0 ≤ bc.τT u := by
    intro u
    have h1 := hτ0 u
    have h2 : (0 : ℝ) ≤ ((2 * bc.wp * bc.E : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ 2 * bc.wp * bc.E := by positivity
      exact_mod_cast this
    simp only [BonusCert.τT]; linarith
  refine ⟨antitoneOn_mul_nonneg (hτA.antitoneOn _) (hdA.antitoneOn _) (fun u _ => hτ0' u)
    (fun u _ => hd0 u), fun u _ => mul_nonneg (hτ0' u) (hd0 u), ?_⟩
  have hon := segData_on bc bc.bps 0 hbps
  obtain ⟨-, v5⟩ := segData_integral bc hok (fun sd => [sd.phi])
    (fun z => bc.τT z * bc.dT z) (fun sd hsd z hz => by
      rw [(hon sd hsd z hz).2.2]; simp [evalP])
  rw [v5]
  have : bc.f * integ5 bc ≤ bc.E := h5
  simp only [integ5] at this
  exact_mod_cast this

end PoissonReserve.Paper1
