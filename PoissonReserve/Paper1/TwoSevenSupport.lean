module

public import PoissonReserve.Paper1.TwoSevenLayout
public import PoissonReserve.ReserveSpending

/-!
# The factorial profile on one compatible support, from bounds by support type

`TwoSevenHyp` collects bounds for the inclusion masses of pairs, triples and quadruples of a
two-block network, by the position (same or different source) and privacy of the edges. From
them the degree `2, 3, 4` factorial profile with `γ = 1147/25000` holds on every compatible
support. This part is common to the rescue and the redirection law.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
  [DecidableEq E] [DecidableEq B] [DecidableEq R]

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The reserve `γ = g / 2` for `g = 1147/12500`. -/
abbrev γ27 : ℝ := 1147 / 25000

/-- Bounds by support type for an inclusion function `incl` of a two-block network. `s, dpp, dps,
dss` are the same-block, private–private, private–any and any–any pair bounds. -/
structure TwoSevenHyp (net : PhysicalIncidence E B R) (incl : Finset E → ℝ)
    (p s dpp dps dss : ℝ) : Prop where
  p0 : 0 ≤ p
  same2 : ∀ e f, e ≠ f → compatibleSet (physicalCompatible net) {e, f} →
    net.source e = net.source f → incl {e, f} ≤ s
  diff2 : ∀ e f, e ≠ f → compatibleSet (physicalCompatible net) {e, f} →
    net.source e ≠ net.source f → incl {e, f} ≤ dss
  diffP : ∀ e f, e ≠ f → compatibleSet (physicalCompatible net) {e, f} →
    net.source e ≠ net.source f → net.requester e = none → incl {e, f} ≤ dps
  diffPP : ∀ e f, e ≠ f → compatibleSet (physicalCompatible net) {e, f} →
    net.source e ≠ net.source f → net.requester e = none → net.requester f = none →
    incl {e, f} ≤ dpp
  s0 : 0 ≤ s
  sBound : s ≤ 77 / 50 * p ^ 2
  dBound : dss ≤ 127 / 100 * p ^ 2
  dpp0 : 0 ≤ dpp
  dss0 : 0 ≤ dss
  hY : (s - dps) ^ 2 ≤ dpp * dss
  hA : 0 < 4 * ((1 - γ27) * p ^ 2) - 2 * dpp
  hAC : (4 * ((1 - γ27) * p ^ 2) - 2 * (s + dps)) ^ 2 ≤
    (4 * ((1 - γ27) * p ^ 2) - 2 * dpp) * (4 * ((1 - γ27) * p ^ 2) - 2 * dss)
  tri : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → compatibleSet (physicalCompatible net) {x, y, z} →
    net.source x = net.source y → net.source z ≠ net.source x → incl {x, y, z} ≤ 27 / 10 * p ^ 3
  tri1 : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → compatibleSet (physicalCompatible net) {x, y, z} →
    net.source x = net.source y → net.source z ≠ net.source x → net.requester x = none →
    net.requester z = none → incl {x, y, z} ≤ 44 / 25 * p ^ 3
  tri2 : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → compatibleSet (physicalCompatible net) {x, y, z} →
    net.source x = net.source y → net.source z ≠ net.source x → net.requester x = none →
    incl {x, y, z} ≤ 127 / 50 * p ^ 3
  quad : ∀ T : Finset E, compatibleSet (physicalCompatible net) T → T.card = 4 →
    incl T ≤ 26 / 5 * p ^ 4

theorem degreeProfile27_two : degreeProfile γ27 2 = 1 - γ27 := by
  simp [degreeProfile, Finset.prod_range_succ]

theorem degreeProfile27_three : degreeProfile γ27 3 = (1 - γ27) * (1 - 2 * γ27) := by
  simp [degreeProfile, Finset.prod_range_succ]

theorem degreeProfile27_four :
    degreeProfile γ27 4 = (1 - γ27) * (1 - 2 * γ27) * (1 - 3 * γ27) := by
  simp [degreeProfile, Finset.prod_range_succ]

theorem monomial_two {a b : E} (hab : a ≠ b) (w : E → ℝ) : monomial {a, b} w = w a * w b := by
  simp [monomial, Finset.prod_pair hab]

theorem monomial_three {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : E → ℝ) :
    monomial {a, b, c} w = w a * w b * w c := by
  simp [monomial, Finset.prod_insert, hab, hac, hbc]; ring

theorem monomial_four {a b c d : E} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (w : E → ℝ) :
    monomial {a, b, c, d} w = w a * w b * w c * w d := by
  simp [monomial, Finset.prod_insert, hab, hac, had, hbc, hbd, hcd]; ring

section Cases

variable {net : PhysicalIncidence E B R} {incl : Finset E → ℝ} {p s dpp dps dss : ℝ}
  (H : TwoSevenHyp net incl p s dpp dps dss)
include H

theorem ts_pair_le (a b : E) (hab : a ≠ b) (hT : compatibleSet (physicalCompatible net) {a, b}) :
    incl {a, b} ≤ 77 / 50 * p ^ 2 := by
  by_cases h : net.source a = net.source b
  · exact (H.same2 a b hab hT h).trans H.sBound
  · exact (H.diff2 a b hab hT h).trans (H.dBound.trans (by nlinarith [sq_nonneg p]))

theorem ts_deg2_card2 (a b : E) (hab : a ≠ b)
    (hT : compatibleSet (physicalCompatible net) {a, b}) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    2 * (incl {a, b} * (w a * w b)) ≤ (p * (w a + w b)) ^ 2 * (1 - γ27) := by
  have h1 := mul_le_mul_of_nonneg_right (ts_pair_le H a b hab hT) (mul_nonneg (hw a) (hw b))
  have h2 := deg2_two_ineq (77 / 50 * p ^ 2) ((1 - γ27) * p ^ 2) (w a) (w b) (hw a) (hw b)
    (by positivity) (by nlinarith [sq_nonneg p])
  linear_combination 2 * h1 + h2

theorem ts_deg2_card3 (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : compatibleSet (physicalCompatible net) {a, b, c}) (hs : net.source a = net.source b)
    (hs' : net.source c ≠ net.source a) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    2 * (incl {a, b} * (w a * w b) + incl {a, c} * (w a * w c) + incl {b, c} * (w b * w c)) ≤
      (p * (w a + w b + w c)) ^ 2 * (1 - γ27) := by
  have c1 : compatibleSet (physicalCompatible net) {a, b} :=
    compatibleSet_subset hT (by intro x; simp; tauto)
  have c2 : compatibleSet (physicalCompatible net) {a, c} :=
    compatibleSet_subset hT (by intro x; simp; tauto)
  have c3 : compatibleSet (physicalCompatible net) {b, c} :=
    compatibleSet_subset hT (by intro x; simp; tauto)
  have b1 := (H.same2 a b hab c1 hs).trans H.sBound
  have b2 := (H.diff2 a c hac c2 (fun h => hs' h.symm)).trans H.dBound
  have b3 := (H.diff2 b c hbc c3 (fun h => hs' (h.symm.trans hs.symm))).trans H.dBound
  have h1 := mul_le_mul_of_nonneg_right b1 (mul_nonneg (hw a) (hw b))
  have h2 := mul_le_mul_of_nonneg_right b2 (mul_nonneg (hw a) (hw c))
  have h3 := mul_le_mul_of_nonneg_right b3 (mul_nonneg (hw b) (hw c))
  have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
  have Q := deg2_three_ineq (77 / 50 * p ^ 2) (127 / 100 * p ^ 2) ((1 - γ27) * p ^ 2)
    (w a) (w b) (w c) (hw a) (hw b) (hw c) (by positivity) (by nlinarith) (by positivity)
    (by nlinarith [mul_nonneg hp2 hp2])
  linear_combination 2 * h1 + 2 * h2 + 2 * h3 + Q

theorem ts_deg2_card4 (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f) (hev : e ≠ v)
    (hef : e ≠ f) (hvf : v ≠ f) (hT : compatibleSet (physicalCompatible net) {u, e, v, f})
    (hse : net.source e = net.source u) (hsf : net.source f = net.source v)
    (hsuv : net.source u ≠ net.source v) (hru : net.requester u = none)
    (hrv : net.requester v = none) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    2 * (incl {u, e} * (w u * w e) + incl {u, v} * (w u * w v) + incl {u, f} * (w u * w f) +
      incl {e, v} * (w e * w v) + incl {e, f} * (w e * w f) + incl {v, f} * (w v * w f)) ≤
      (p * (w u + w e + w v + w f)) ^ 2 * (1 - γ27) := by
  have sub : ∀ x y, x ∈ ({u, e, v, f} : Finset E) → y ∈ ({u, e, v, f} : Finset E) →
      compatibleSet (physicalCompatible net) {x, y} := by
    intro x y hx hy
    exact compatibleSet_subset hT (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
  have b1 := H.same2 u e hue (sub u e (by simp) (by simp)) hse.symm
  have b2 := H.diffPP u v huv (sub u v (by simp) (by simp)) hsuv hru hrv
  have b3 := H.diffP u f huf (sub u f (by simp) (by simp)) (by rw [hsf]; exact hsuv) hru
  have b4 : incl {e, v} ≤ dps := by
    rw [Finset.pair_comm]
    exact H.diffP v e (Ne.symm hev) (sub v e (by simp) (by simp))
      (by rw [hse]; exact Ne.symm hsuv) hrv
  have b5 := H.diff2 e f hef (sub e f (by simp) (by simp)) (by rw [hse, hsf]; exact hsuv)
  have b6 := H.same2 v f hvf (sub v f (by simp) (by simp)) hsf.symm
  have h1 := mul_le_mul_of_nonneg_right b1 (mul_nonneg (hw u) (hw e))
  have h2 := mul_le_mul_of_nonneg_right b2 (mul_nonneg (hw u) (hw v))
  have h3 := mul_le_mul_of_nonneg_right b3 (mul_nonneg (hw u) (hw f))
  have h4 := mul_le_mul_of_nonneg_right b4 (mul_nonneg (hw e) (hw v))
  have h5 := mul_le_mul_of_nonneg_right b5 (mul_nonneg (hw e) (hw f))
  have h6 := mul_le_mul_of_nonneg_right b6 (mul_nonneg (hw v) (hw f))
  have Q := deg2_four_ineq s dpp dps dss ((1 - γ27) * p ^ 2) (w u) (w e) (w v) (w f)
    (hw u) (hw e) (hw v) (hw f) H.dpp0 H.dss0 H.hY H.hA H.hAC
  linear_combination 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + Q

theorem ts_deg3_card3 (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : compatibleSet (physicalCompatible net) {a, b, c}) (hs : net.source a = net.source b)
    (hs' : net.source c ≠ net.source a) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    6 * (incl {a, b, c} * (w a * w b * w c)) ≤
      (p * (w a + w b + w c)) ^ 3 * ((1 - γ27) * (1 - 2 * γ27)) := by
  have b1 := H.tri a b c hab hac hbc hT hs hs'
  have h1 := mul_le_mul_of_nonneg_right b1
    (mul_nonneg (mul_nonneg (hw a) (hw b)) (hw c))
  have hp3 : 0 ≤ p ^ 3 := pow_nonneg H.p0 3
  have Q := deg3_three_ineq (27 / 10 * p ^ 3) ((1 - γ27) * (1 - 2 * γ27) * p ^ 3)
    (w a) (w b) (w c) (hw a) (hw b) (hw c) (by positivity) (by nlinarith)
  linear_combination 6 * h1 + Q

theorem ts_deg3_card4 (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f) (hev : e ≠ v)
    (hef : e ≠ f) (hvf : v ≠ f) (hT : compatibleSet (physicalCompatible net) {u, e, v, f})
    (hse : net.source e = net.source u) (hsf : net.source f = net.source v)
    (hsuv : net.source u ≠ net.source v) (hru : net.requester u = none)
    (hrv : net.requester v = none) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    6 * (incl {u, e, v} * (w u * w e * w v) + incl {u, e, f} * (w u * w e * w f) +
      incl {u, v, f} * (w u * w v * w f) + incl {e, v, f} * (w e * w v * w f)) ≤
      (p * (w u + w e + w v + w f)) ^ 3 * ((1 - γ27) * (1 - 2 * γ27)) := by
  have sub : ∀ x y z, x ∈ ({u, e, v, f} : Finset E) → y ∈ ({u, e, v, f} : Finset E) →
      z ∈ ({u, e, v, f} : Finset E) → compatibleSet (physicalCompatible net) {x, y, z} := by
    intro x y z hx hy hz
    exact compatibleSet_subset hT (by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption)
  have b1 := H.tri1 u e v hue huv hev (sub u e v (by simp) (by simp) (by simp)) hse.symm
    (Ne.symm hsuv) hru hrv
  have b2 := H.tri2 u e f hue huf hef (sub u e f (by simp) (by simp) (by simp)) hse.symm
    (by rw [hsf]; exact Ne.symm hsuv) hru
  have b3 : incl {u, v, f} ≤ 44 / 25 * p ^ 3 := by
    have : ({u, v, f} : Finset E) = {v, f, u} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]
    exact H.tri1 v f u hvf (Ne.symm huv) (Ne.symm huf) (sub v f u (by simp) (by simp) (by simp))
      hsf.symm hsuv hrv hru
  have b4 : incl {e, v, f} ≤ 127 / 50 * p ^ 3 := by
    have : ({e, v, f} : Finset E) = {v, f, e} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]
    exact H.tri2 v f e hvf (Ne.symm hev) (Ne.symm hef) (sub v f e (by simp) (by simp) (by simp))
      hsf.symm (by rw [hse]; exact hsuv) hrv
  have m1 : 0 ≤ w u * w e * w v := by have := hw u; have := hw e; have := hw v; positivity
  have m2 : 0 ≤ w u * w e * w f := by have := hw u; have := hw e; have := hw f; positivity
  have m3 : 0 ≤ w u * w v * w f := by have := hw u; have := hw v; have := hw f; positivity
  have m4 : 0 ≤ w e * w v * w f := by have := hw e; have := hw v; have := hw f; positivity
  have h1 := mul_le_mul_of_nonneg_right b1 m1
  have h2 := mul_le_mul_of_nonneg_right b2 m2
  have h3 := mul_le_mul_of_nonneg_right b3 m3
  have h4 := mul_le_mul_of_nonneg_right b4 m4
  have Q := deg3_four_ineq (p ^ 3) ((1 - γ27) * (1 - 2 * γ27)) (w u) (w e) (w v) (w f)
    (pow_nonneg H.p0 3) (hw u) (hw e) (hw v) (hw f) (by norm_num)
  linear_combination 6 * h1 + 6 * h2 + 6 * h3 + 6 * h4 + Q

theorem ts_deg4_card4 (u e v f : E) (hue : u ≠ e) (huv : u ≠ v) (huf : u ≠ f) (hev : e ≠ v)
    (hef : e ≠ f) (hvf : v ≠ f) (hT : compatibleSet (physicalCompatible net) {u, e, v, f})
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    24 * (incl {u, e, v, f} * (w u * w e * w v * w f)) ≤
      (p * (w u + w e + w v + w f)) ^ 4 * ((1 - γ27) * (1 - 2 * γ27) * (1 - 3 * γ27)) := by
  have hc : ({u, e, v, f} : Finset E).card = 4 := by
    simp [hue, huv, huf, hev, hef, hvf]
  have b1 := H.quad _ hT hc
  have m : 0 ≤ w u * w e * w v * w f := by
    have := hw u; have := hw e; have := hw v; have := hw f; positivity
  have h1 := mul_le_mul_of_nonneg_right b1 m
  have hp4 : 0 ≤ p ^ 4 := pow_nonneg H.p0 4
  have Q := deg4_four_ineq (26 / 5 * p ^ 4)
    ((1 - γ27) * (1 - 2 * γ27) * (1 - 3 * γ27) * p ^ 4) (w u) (w e) (w v) (w f)
    (hw u) (hw e) (hw v) (hw f) (by positivity) (by nlinarith)
  linear_combination 24 * h1 + Q

end Cases

end PoissonReserve.Paper1
