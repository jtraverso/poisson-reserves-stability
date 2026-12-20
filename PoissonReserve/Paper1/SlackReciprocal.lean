module

public import PoissonReserve.Paper1.SlackPair

/-!
# P3: reciprocal pairs of full blocks, for every set of pinned edges
-/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] {o : Bool}

/-- Half of a reciprocal pair: `b` has outputs `e → c` and `x`, and the single input `f` from `c`. -/
structure Half (net : RedirectionIncidence E B) (b c : B) (e f x : E) : Prop where
  ne : x ≠ e
  re : net.requester e = some c
  sf : net.source f = c
  outs : ∀ a, net.source a = b ↔ a = e ∨ a = x
  ins : ∀ a, net.requester a = some b ↔ a = f
  rx : net.requester x ≠ some c

def extOf (net : RedirectionIncidence E B) (A : Finset E) (x : E) : Ext :=
  if x ∈ A then .pin (port net A x).isSome else .free (port net A x)

omit [Fintype B] in
theorem extOf_size (net : RedirectionIncidence E B) (A : Finset E) (x : E) :
    (extOf net A x).size = sz (port net A x) := by
  unfold extOf; split_ifs <;> cases port net A x <;> rfl

omit [Fintype B] in
theorem extOf_pinned (net : RedirectionIncidence E B) (A : Finset E) (x : E) :
    (extOf net A x).pinned = decide (x ∈ A) := by
  unfold extOf; split_ifs with h <;> simp [Ext.pinned, h]

/-- Value on the free edges only. -/
def mask (A : Finset E) (y : E → ℝ) (e : E) : ℝ := if e ∈ A then 0 else y e

namespace Half
variable {net : RedirectionIncidence E B} {A : Finset E} {b c : B} {e f x : E}

omit [Fintype B] in
theorem counts (p : Half net b c e f x) :
    pinOut net A b = (decide (e ∈ A)).toNat + (decide (x ∈ A)).toNat ∧
    pinIn net A b = (decide (f ∈ A)).toNat ∧
    pinShared net A b = (decide (e ∈ A)).toNat + (if x ∈ A then sz (port net A x) else 0) := by
  have h1 : outgoingEdges net.source A b = ({e, x} : Finset E).filter (· ∈ A) := by
    ext a; simp only [outgoingEdges, Finset.mem_filter, p.outs, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  have h2 : incomingEdges net.requester A b = ({f} : Finset E).filter (· ∈ A) := by
    ext a; simp only [incomingEdges, Finset.mem_filter, p.ins, Finset.mem_singleton]; tauto
  have h3 : (A.filter fun a => net.source a = b ∧ net.requester a ≠ none) =
      ({e, x} : Finset E).filter fun a => a ∈ A ∧ net.requester a ≠ none := by
    ext a; simp only [Finset.mem_filter, p.outs, Finset.mem_insert, Finset.mem_singleton]; tauto
  refine ⟨?_, ?_, ?_⟩
  · unfold pinOut
    rw [h1, Finset.card_filter, Finset.sum_pair (f := fun a => if a ∈ A then 1 else 0) p.ne.symm]
    by_cases he : e ∈ A <;> by_cases hx : x ∈ A <;> simp [he, hx]
  · unfold pinIn
    rw [h2, Finset.card_filter, Finset.sum_singleton]
    by_cases hf : f ∈ A <;> simp [hf]
  · unfold pinShared
    rw [h3, Finset.card_filter, Finset.sum_pair
      (f := fun a => if a ∈ A ∧ net.requester a ≠ none then 1 else 0) p.ne.symm, p.re]
    unfold port sz
    cases hr : net.requester x <;> by_cases he : e ∈ A <;> by_cases hx : x ∈ A <;> simp [he, hx]

omit [Fintype B] in
theorem mu (p : Half net b c e f x) : blockMu o net b = topologyCoeff o (1 + sz (port net A x)) := by
  have h1 : outgoingEdges net.source Finset.univ b = {e, x} := by
    ext a; simp [outgoingEdges, p.outs]
  have h2 : incomingEdges net.requester Finset.univ b = {f} := by
    ext a; simp [incomingEdges, p.ins]
  have h3 : sharedOut net b = ({e, x} : Finset E).filter fun a => net.requester a ≠ none := by
    ext a; simp only [sharedOut, Finset.mem_filter, p.outs, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, true_and]
  unfold blockMu
  rw [ite_eq_left ⟨by rw [h1, Finset.card_pair p.ne.symm], by rw [h2, Finset.card_singleton]⟩, h3,
    Finset.card_filter, Finset.sum_pair (f := fun a => if net.requester a ≠ none then 1 else 0)
      p.ne.symm, p.re]
  unfold port sz
  cases net.requester x <;> simp

/-- Explicit slack of one member, for arbitrary pinned edges. -/
theorem slack (p : Half net b c e f x) (h : ℝ) (θ : B → B → ℝ) (H : Bool → ℝ → ℝ)
    (π : PriceR ℝ) (y : E → ℝ) (hrec : recN net b = 1) :
    priceSlack o net h θ H π A y b =
      LocalOk.qqBud π (decide (e ∈ A)) (decide (f ∈ A)) (extOf net A x) +
        (if f ∈ A then 0 else π.lab (isCT net A b)) - (if e ∈ A then 0 else π.lab (isCT net A c)) +
        (mask A y e ^ 2 - 2 * mask A y e) + (mask A y x ^ 2 - 2 * mask A y x) -
        (if x ∈ A then 0 else portVal H (.free (port net A x)) (y x)) -
        2 * excOO (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) *
          (mask A y e * mask A y x) -
        2 * excOI (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) *
          (mask A y e * mask A y f * (1 + θ b c * excOI (topoFactor (blockMu o net c) h)
            (pinOut net A c) (pinIn net A c)) + mask A y x * mask A y f) -
        (if e ∈ A then 0 else H (isCT net A c) (y e)) +
        (if f ∈ A then 0 else H (isCT net A b) (y f)) := by
  have hO : freeOut net A b = ({e, x} : Finset E).filter (· ∉ A) := by
    ext a; simp only [freeOut, Finset.mem_filter, p.outs, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_compl]; tauto
  have hI : freeIn net A b = ({f} : Finset E).filter (· ∉ A) := by
    ext a; simp only [freeIn, Finset.mem_filter, p.ins, Finset.mem_singleton, Finset.mem_compl]
    tauto
  have hpe : port net A e = some (isCT net A c) := by simp [port, p.re]
  have r1 : ∀ g : B → ℕ → ℕ → ℝ, revExtra net g θ A b e f =
      θ b c * excOI (g c) (pinOut net A c) (pinIn net A c) := fun g => by
    unfold revExtra; rw [p.sf, ite_eq_left p.re]
  have r2 : ∀ g : B → ℕ → ℕ → ℝ, revExtra net g θ A b x f = 0 := fun g => by
    unfold revExtra; rw [p.sf, ite_eq_right p.rx]
  obtain ⟨c1, c2, c3⟩ := p.counts (A := A)
  have hfs := freeShared_port net A b
  rw [priceSlack_eq, hrec]
  have hex : extOf net A x = if x ∈ A then .pin (port net A x).isSome else .free (port net A x) :=
    rfl
  by_cases he : e ∈ A <;> by_cases hx : x ∈ A
  · have hO' : freeOut net A b = ∅ := by
      rw [hO]; ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]; rintro ⟨rfl | rfl, h'⟩ <;> contradiction
    by_cases hf : f ∈ A
    · have hI' : freeIn net A b = ∅ := by rw [hI, Finset.filter_singleton]; simp [hf]
      rw [hO', Finset.sum_empty] at hfs
      rw [hO', hI', hfs, c3, hex]
      simp [he, hx, hf, c1, c2, mask, LocalOk.qqBud, Ext.pinned, Ext.size, sz, PriceR.bud]
      cases port net A x <;> simp
    · have hI' : freeIn net A b = {f} := by rw [hI, Finset.filter_singleton]; simp [hf]
      rw [hO', Finset.sum_empty] at hfs
      rw [hO', hI', hfs, c3, hex]
      simp [he, hx, hf, c1, c2, mask, LocalOk.qqBud, Ext.pinned, Ext.size, sz, PriceR.bud]
      cases port net A x <;> simp <;> ring
  · have hO' : freeOut net A b = {x} := by
      rw [hO]; ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h'⟩
        · contradiction
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hx⟩
    by_cases hf : f ∈ A
    · have hI' : freeIn net A b = ∅ := by rw [hI, Finset.filter_singleton]; simp [hf]
      rw [hO', Finset.sum_singleton] at hfs
      rw [hO', hI', hfs, c3, hex]
      simp [he, hx, hf, c1, c2, mask, LocalOk.qqBud, Ext.pinned, Ext.size, PriceR.bud]
      ring
    · have hI' : freeIn net A b = {f} := by rw [hI, Finset.filter_singleton]; simp [hf]
      rw [hO', Finset.sum_singleton] at hfs
      rw [hO', hI', hfs, c3, hex]
      simp [he, hx, hf, c1, c2, mask, LocalOk.qqBud, Ext.pinned, Ext.size, PriceR.bud, r2]
      ring
  · have hO' : freeOut net A b = {e} := by
      rw [hO]; ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h'⟩
        · rfl
        · contradiction
      · rintro rfl; exact ⟨Or.inl rfl, he⟩
    by_cases hf : f ∈ A
    · have hI' : freeIn net A b = ∅ := by rw [hI, Finset.filter_singleton]; simp [hf]
      rw [hO', Finset.sum_singleton, hpe] at hfs
      rw [hO', hI', hfs, c3, hex]
      simp [he, hx, hf, c1, c2, mask, LocalOk.qqBud, Ext.pinned, Ext.size, sz, PriceR.bud, hpe,
        PriceR.fl, portVal]
      cases port net A x <;> simp <;> ring
    · have hI' : freeIn net A b = {f} := by rw [hI, Finset.filter_singleton]; simp [hf]
      rw [hO', Finset.sum_singleton, hpe] at hfs
      rw [hO', hI', hfs, c3, hex]
      simp [he, hx, hf, c1, c2, mask, LocalOk.qqBud, Ext.pinned, Ext.size, sz, PriceR.bud, hpe,
        PriceR.fl, portVal, r1]
      cases port net A x <;> simp <;> ring
  · have hO' : freeOut net A b = {e, x} := by
      rw [hO]; ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, he⟩
        · exact ⟨Or.inr rfl, hx⟩
    rw [hO', Finset.sum_pair p.ne.symm, hpe] at hfs
    rw [hO', pair_sum y e x p.ne.symm, Finset.card_pair p.ne.symm, Finset.sum_pair p.ne.symm,
      Finset.sum_pair p.ne.symm, Finset.sum_pair p.ne.symm, hfs, c3, hex]
    by_cases hf : f ∈ A
    · have hI' : freeIn net A b = ∅ := by rw [hI, Finset.filter_singleton]; simp [hf]
      rw [hI']
      simp [he, hx, hf, c1, c2, mask, LocalOk.qqBud, Ext.pinned, Ext.size, sz, PriceR.bud, hpe,
        PriceR.fl, portVal]
      ring
    · have hI' : freeIn net A b = {f} := by rw [hI, Finset.filter_singleton]; simp [hf]
      rw [hI']
      simp [he, hx, hf, c1, c2, mask, LocalOk.qqBud, Ext.pinned, Ext.size, sz, PriceR.bud, hpe,
        PriceR.fl, portVal, r1, r2]
      ring

/-- Coefficients of the excesses of one member in the catalogue. -/
theorem coeffs (p : Half net b c e f x) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (X : ℚ)
    (hX : timeX h ≤ X) (hX1 : X ≤ 1/4) :
    (e ∉ A → x ∉ A → excOO (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) ≤
      ((if f ∈ A then cOO o X (1 + sz (port net A x)) else 1/2 : ℚ) : ℝ)) ∧
    (f ∉ A → (e ∉ A ∨ x ∉ A) →
      0 ≤ excOI (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) ∧
      excOI (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) ≤
      ((if e ∈ A ∨ x ∈ A then cOI o X (1 + sz (port net A x)) else cA o X (1 + sz (port net A x)) : ℚ)
        : ℝ)) := by
  obtain ⟨c1, c2, -⟩ := p.counts (A := A)
  rw [p.mu (A := A), c1, c2]
  set m := 1 + sz (port net A x)
  have hn := exc_nonneg h0 _ (topologyCoeff_bounds (o := o) m).1
    (by linarith [(topologyCoeff_bounds (o := o) m).2]) h1
  constructor
  · intro he hx
    by_cases hf : f ∈ A
    · simpa [he, hx, hf] using excOO_01_le h0 hX hX1 m
    · simp only [he, hx, hf, decide_false, Bool.toNat_false, ite_false, Nat.add_zero]
      rw [excOO_00]; norm_num
  · intro hf hex
    by_cases he : e ∈ A
    · have hx : x ∉ A := hex.resolve_left (not_not.2 he)
      simpa [he, hx, hf] using And.intro hn.2.1 (excOI_10_le h0 hX hX1 m)
    · by_cases hx : x ∈ A
      · simpa [he, hx, hf] using And.intro hn.2.1 (excOI_10_le h0 hX hX1 m)
      · simpa [he, hx, hf] using And.intro hn.1 (excOI_00_le h0 hX hX1 m)

end Half

/-- **Reciprocal pairs.** -/
theorem reciprocal_nonneg (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (X : ℚ) (hX : timeX h ≤ X) (hX1 : X ≤ 1/4) (θ : B → B → ℝ) (H : Bool → ℝ → ℝ) (π : PriceR ℝ)
    (hloc : LocalOk o X H π) (A : Finset E) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) (b c : B) (e f x w : E)
    (p : Half net b c e f x) (q : Half net c b f e w) (hb : recN net b = 1) (hc : recN net c = 1)
    (hθ : θ b c = 1/2) (hθ' : θ c b = 1/2) :
    0 ≤ priceSlack o net h θ H π A y b + priceSlack o net h θ H π A y c := by
  have hm : ∀ a, 0 ≤ mask A y a := fun a => by unfold mask; split_ifs; exacts [le_rfl, hy a]
  have hm0 : ∀ a, a ∈ A → mask A y a = 0 := fun a ha => by simp [mask, ha]
  rw [p.slack h θ H π y hb, q.slack h θ H π y hc, hθ, hθ']
  obtain ⟨oo1, oi1⟩ := p.coeffs (o := o) (A := A) h h0 h1 X hX hX1
  obtain ⟨oo2, oi2⟩ := q.coeffs (o := o) (A := A) h h0 h1 X hX hX1
  have hz := hloc.qq (decide (e ∈ A)) (decide (f ∈ A)) (extOf net A x) (extOf net A w)
    (mask A y e) (mask A y f) (mask A y x) (mask A y w) (hm e) (hm f) (hm x) (hm w)
  simp only [Cfg.form, form0, Form4.quad, extOf_size, extOf_pinned, Bool.or_eq_true,
    decide_eq_true_eq] at hz
  generalize excOO (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) = O1 at *
  generalize excOO (topoFactor (blockMu o net c) h) (pinOut net A c) (pinIn net A c) = O2 at *
  generalize excOI (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) = I1 at *
  generalize excOI (topoFactor (blockMu o net c) h) (pinOut net A c) (pinIn net A c) = I2 at *
  have P1 : portVal H (freeIf (decide (e ∈ A))) (mask A y e) = 0 := by
    by_cases he : e ∈ A <;> simp [freeIf, portVal, mask, he]
  have P2 : portVal H (freeIf (decide (f ∈ A))) (mask A y f) = 0 := by
    by_cases he : f ∈ A <;> simp [freeIf, portVal, mask, he]
  have P3 : ∀ a, portVal H (extOf net A a).port (mask A y a) =
      if a ∈ A then 0 else portVal H (.free (port net A a)) (y a) := fun a => by
    by_cases he : a ∈ A <;> simp [extOf, Ext.port, portVal, mask, he]
  rw [P1, P2, P3 x, P3 w] at hz
  set m1 := 1 + sz (port net A x)
  set m2 := 1 + sz (port net A w)
  have T12 : (I1 + I2 + I1 * I2) * (mask A y e * mask A y f) ≤
      ((if e ∈ A ∨ f ∈ A then 0 else par (if e ∈ A ∨ x ∈ A then cOI o X m1 else cA o X m1)
        (if f ∈ A ∨ w ∈ A then cOI o X m2 else cA o X m2) : ℚ) : ℝ) * (mask A y e * mask A y f) := by
    by_cases he : e ∈ A
    · simp [hm0 e he]
    by_cases hf : f ∈ A
    · simp [hm0 f hf]
    have a1 := oi1 hf (Or.inl he)
    have a2 := oi2 he (Or.inl hf)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hm e) (hm f))
    rw [ite_eq_right (by tauto)]
    simp only [par]
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul]
    exact par_mono a1.1 a2.1 a1.2 a2.2
  have T13 : O1 * (mask A y e * mask A y x) ≤ ((if e ∈ A ∨ x ∈ A then 0 else
      if f ∈ A then cOO o X m1 else 1/2 : ℚ) : ℝ) * (mask A y e * mask A y x) := by
    by_cases he : e ∈ A
    · simp [hm0 e he]
    by_cases hx : x ∈ A
    · simp [hm0 x hx]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hm e) (hm x))
    rw [ite_eq_right (by tauto)]
    exact oo1 he hx
  have T24 : O2 * (mask A y f * mask A y w) ≤ ((if f ∈ A ∨ w ∈ A then 0 else
      if e ∈ A then cOO o X m2 else 1/2 : ℚ) : ℝ) * (mask A y f * mask A y w) := by
    by_cases he : f ∈ A
    · simp [hm0 f he]
    by_cases hx : w ∈ A
    · simp [hm0 w hx]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hm f) (hm w))
    rw [ite_eq_right (by tauto)]
    exact oo2 he hx
  have T14 : I2 * (mask A y w * mask A y e) ≤ ((if e ∈ A ∨ w ∈ A then 0 else
      if f ∈ A ∨ w ∈ A then cOI o X m2 else cA o X m2 : ℚ) : ℝ) * (mask A y w * mask A y e) := by
    by_cases he : e ∈ A
    · simp [hm0 e he]
    by_cases hx : w ∈ A
    · simp [hm0 w hx]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hm w) (hm e))
    rw [ite_eq_right (by tauto)]
    exact (oi2 he (Or.inr hx)).2
  have T23 : I1 * (mask A y x * mask A y f) ≤ ((if f ∈ A ∨ x ∈ A then 0 else
      if e ∈ A ∨ x ∈ A then cOI o X m1 else cA o X m1 : ℚ) : ℝ) * (mask A y x * mask A y f) := by
    by_cases he : f ∈ A
    · simp [hm0 f he]
    by_cases hx : x ∈ A
    · simp [hm0 x hx]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hm x) (hm f))
    rw [ite_eq_right (by tauto)]
    exact (oi1 he (Or.inr hx)).2
  simp only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, mul_zero, add_zero] at hz
  linarith

end PoissonReserve.Paper1
