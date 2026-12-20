module

public import PoissonReserve.Paper1.SlackForm
public import PoissonReserve.Paper1.CoefCompare
public import PoissonReserve.Paper1.LocalUse

/-!
# P3: the slack of a single block is nonnegative
-/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B] {o : Bool}

/-- Label of a receiver: a full block with one pinned output and both other edges free. -/
def isCT (net : RedirectionIncidence E B) (A : Finset E) (b : B) : Bool :=
  decide (pinOut net A b = 1 ∧ pinIn net A b = 0 ∧ (freeOut net A b).card = 1 ∧
    (freeIn net A b).card = 1)

def port (net : RedirectionIncidence E B) (A : Finset E) (e : E) : Option Bool :=
  (net.requester e).map (isCT net A)

def PriceR.toPrice (π : PriceR ℝ) : Price :=
  ⟨π.d, π.u, π.p, π.lab, π.w, 2 * π.qh, π.vB, π.t⟩

open Classical in
def recN (net : RedirectionIncidence E B) (b : B) : ℕ := if b ∈ reciprocalBlocks net then 1 else 0

/-- Slack attached to a certified price. -/
def priceSlack (o : Bool) (net : RedirectionIncidence E B) (h : ℝ) (θ : B → B → ℝ) (H : Bool → ℝ → ℝ)
    (π : PriceR ℝ) (A : Finset E) (y : E → ℝ) (b : B) : ℝ :=
  blockSlack net (fun b => topoFactor (blockMu o net b) h) θ (fun b => H (isCT net A b))
    (priceBudget net π.toPrice (isCT net A) A) A y b

omit [Fintype B] in
theorem outPotential_port (net : RedirectionIncidence E B) (A : Finset E) (H : Bool → ℝ → ℝ)
    (y : E → ℝ) (e : E) : outPotential net (fun b => H (isCT net A b)) y e =
      portVal H (.free (port net A e)) (y e) := by
  unfold outPotential port
  cases net.requester e <;> simp [portVal]

omit [Fintype B] in
theorem outFlow_port (net : RedirectionIncidence E B) (A : Finset E) (π : PriceR ℝ) (e : E) :
    outFlow net (isCT net A) π.lab e = π.fl (port net A e) := by
  unfold outFlow port
  cases net.requester e <;> simp [PriceR.fl]

omit [Fintype B] in
theorem freeShared_port (net : RedirectionIncidence E B) (A : Finset E) (b : B) :
    freeShared net A b = ∑ e ∈ freeOut net A b, sz (port net A e) := by
  unfold freeShared
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold port sz
  cases net.requester e <;> simp

theorem budget_eq (net : RedirectionIncidence E B) (A : Finset E) (π : PriceR ℝ) (b : B) :
    priceBudget net π.toPrice (isCT net A) A b =
      π.bud (pinOut net A b) (pinIn net A b) (pinShared net A b) (freeOut net A b).card
        (freeShared net A b) ((freeIn net A b).card * π.lab (isCT net A b))
        (∑ e ∈ freeOut net A b, π.fl (port net A e)) (recN net b) := by
  classical
  have h1 : b ∈ branchBlocks net ↔ pinShared net A b + freeShared net A b = 2 := by
    rw [card_shared]; simp [branchBlocks]
  have h2 : (pinPrivate net A b : ℝ) = pinOut net A b - pinShared net A b := by
    rw [← card_private net A b]; push_cast; ring
  have h3 : (∑ e ∈ Aᶜ with net.source e = b, outFlow net (isCT net A) π.lab e) =
      ∑ e ∈ freeOut net A b, π.fl (port net A e) :=
    Finset.sum_congr rfl fun e _ => outFlow_port net A π e
  have h4 : (∑ e ∈ Aᶜ with net.requester e = some b, π.lab (isCT net A b)) =
      (freeIn net A b).card * π.lab (isCT net A b) := by
    rw [Finset.sum_const, nsmul_eq_mul]; rfl
  simp only [priceBudget, PriceR.toPrice, PriceR.bud, recN, h1, h2, h3, h4]
  have h5 : ((Aᶜ.filter fun e => net.source e = b).card : ℝ) = (freeOut net A b).card := rfl
  rw [h5]
  split_ifs <;> push_cast <;> ring

theorem priceSlack_eq (net : RedirectionIncidence E B) (h : ℝ) (θ : B → B → ℝ)
    (H : Bool → ℝ → ℝ) (π : PriceR ℝ) (A : Finset E) (y : E → ℝ) (b : B) :
    priceSlack o net h θ H π A y b =
      π.bud (pinOut net A b) (pinIn net A b) (pinShared net A b) (freeOut net A b).card
        (freeShared net A b) ((freeIn net A b).card * π.lab (isCT net A b))
        (∑ e ∈ freeOut net A b, π.fl (port net A e)) (recN net b) +
      (∑ e ∈ freeOut net A b, (y e ^ 2 - 2 * y e - portVal H (.free (port net A e)) (y e))) -
        excOO (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) *
          (∑ e ∈ freeOut net A b, ∑ f ∈ (freeOut net A b).erase e, y e * y f) -
        2 * excOI (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) *
          (∑ e ∈ freeOut net A b, ∑ f ∈ freeIn net A b, y e * y f *
            (1 + revExtra net (fun b => topoFactor (blockMu o net b) h) θ A b e f)) +
        defII (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) *
          (∑ e ∈ freeIn net A b, ∑ f ∈ (freeIn net A b).erase e, y e * y f) +
        ∑ e ∈ freeIn net A b, H (isCT net A b) (y e) := by
  unfold priceSlack
  rw [blockSlack_split, budget_eq]
  simp only [outPotential_port]

omit [Fintype E] in
theorem pair_sum (y : E → ℝ) (e f : E) (hne : e ≠ f) :
    (∑ a ∈ ({e, f} : Finset E), ∑ b ∈ ({e, f} : Finset E).erase a, y a * y b) =
      2 * (y e * y f) := by
  have h1 : ({e, f} : Finset E).erase e = {f} := by
    ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro rfl; exact ⟨hne.symm, Or.inr rfl⟩
  have h2 : ({e, f} : Finset E).erase f = {e} := by
    ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro rfl; exact ⟨hne, Or.inl rfl⟩
  rw [Finset.sum_pair (f := fun a => ∑ b ∈ ({e, f} : Finset E).erase a, y a * y b) hne, h1, h2]
  simp only [Finset.sum_singleton]
  ring

theorem blockMu_full (net : RedirectionIncidence E B) (A : Finset E) (b : B)
    (h1 : pinOut net A b + (freeOut net A b).card = 2)
    (h2 : pinIn net A b + (freeIn net A b).card = 1) :
    blockMu o net b = topologyCoeff o (pinShared net A b + freeShared net A b) := by
  unfold blockMu
  rw [ite_eq_left, card_shared]
  exact ⟨by rw [← card_free_out net A, h1], by rw [← card_free_in net A, h2]⟩

theorem blockMu_notFull (net : RedirectionIncidence E B) (A : Finset E) (b : B)
    (h1 : pinOut net A b + (freeOut net A b).card ≠ 2 ∨
      pinIn net A b + (freeIn net A b).card ≠ 1) : blockMu o net b = 1/2 := by
  unfold blockMu
  rw [ite_eq_right]
  rintro ⟨a, c⟩
  rw [← card_free_out net A] at a
  rw [← card_free_in net A] at c
  exact h1.elim (fun h => h a) fun h => h c

theorem blockMu_le_one (net : RedirectionIncidence E B) (b : B) : blockMu o net b ≤ 1 := by
  unfold blockMu topologyCoeff; split_ifs <;> norm_num

/-- The input deficit never hurts. -/
theorem defII_term_nonneg (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (A : Finset E) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) (b : B) :
    0 ≤ defII (topoFactor (blockMu o net b) h) (pinOut net A b) (pinIn net A b) *
      (∑ e ∈ freeIn net A b, ∑ f ∈ (freeIn net A b).erase e, y e * y f) := by
  have hs := (topo_signedFactors net (blockMu o net) (blockMu_ge net) (blockMu_le_one net) h h0 h1
    A).ii b
  have hn : 0 ≤ ∑ e ∈ freeIn net A b, ∑ f ∈ (freeIn net A b).erase e, y e * y f :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => mul_nonneg (hy e) (hy f)
  rcases hs with hs | hs
  · exact mul_nonneg hs hn
  · rw [Finset.sum_eq_zero, mul_zero]
    intro e he
    refine Finset.sum_eq_zero fun f hf => ?_
    have hf' := Finset.mem_of_mem_erase hf
    simp only [freeIn, Finset.mem_filter, Finset.mem_compl] at he hf'
    exact absurd ⟨he.2, hf'.2⟩ (hs e he.1 f hf'.1 (Finset.ne_of_mem_erase hf).symm)

theorem bud_shift (π : PriceR ℝ) (k l ks o os r : ℕ) (a b : ℝ) :
    π.bud k l ks o os a b r = π.bud k l ks o os 0 0 r + a - b := by
  simp only [PriceR.bud]; ring

/-- Two free inputs and one free output. -/
def IsOII (net : RedirectionIncidence E B) (A : Finset E) (b : B) : Prop :=
  (freeOut net A b).card = 1 ∧ (freeIn net A b).card = 2

/-- Scalar inequality for two free inputs, including returns. -/
theorem oii_scalar (x a b y z w : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1/4) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : (a = 0 ∧ b ≤ 1/3) ∨ (a ≤ 1/3 ∧ b = 0) ∨ (a ≤ 53/400 ∧ b ≤ 53/400)) :
    x * y * (z * (1 + a) + w * (1 + b)) ≤
      1/3 * y ^ 2 + z ^ 2 / 12 + w ^ 2 / 12 + 2 * x ^ 2 * (z * w) := by
  set S := z * (1 + a) + w * (1 + b) with hS
  have hSn : 0 ≤ S := by positivity
  have h1 : x * y * S ≤ 1/3 * y ^ 2 + 3/4 * (x ^ 2 * S ^ 2) := by
    nlinarith [sq_nonneg (2 * y - 3 * x * S)]
  have hzw : 0 ≤ z * w := mul_nonneg hz hw
  have h2 : 3/64 * S ^ 2 ≤ z ^ 2 / 12 + w ^ 2 / 12 + 1/8 * (z * w) := by
    rcases hab with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · have : S ≤ z + w * (4/3) := by rw [hS, ha']; nlinarith
      have : S ^ 2 ≤ (z + w * (4/3)) ^ 2 := pow_le_pow_left₀ hSn this 2
      nlinarith [sq_nonneg z]
    · have : S ≤ z * (4/3) + w := by rw [hS, hb']; nlinarith
      have : S ^ 2 ≤ (z * (4/3) + w) ^ 2 := pow_le_pow_left₀ hSn this 2
      nlinarith [sq_nonneg w]
    · have : S ≤ (453/400) * (z + w) := by rw [hS]; nlinarith
      have : S ^ 2 ≤ ((453/400) * (z + w)) ^ 2 := pow_le_pow_left₀ hSn this 2
      nlinarith [sq_nonneg z, sq_nonneg w]
  have hx2 : x ^ 2 ≤ 1/16 := by nlinarith
  have h3 : 3/4 * (x ^ 2 * S ^ 2) ≤ 16 * x ^ 2 * (z ^ 2 / 12 + w ^ 2 / 12 + 1/8 * (z * w)) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg x)]
  have h4 : 16 * x ^ 2 * (z ^ 2 / 12 + w ^ 2 / 12) ≤ z ^ 2 / 12 + w ^ 2 / 12 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx2) (by positivity : 0 ≤ z ^ 2 / 12 + w ^ 2 / 12)]
  nlinarith

/-- **Single blocks.** -/
theorem solo_nonneg (net : RedirectionIncidence E B) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (X : ℚ)
    (hX : timeX h ≤ X) (hX1 : X ≤ 1/4) (θ : B → B → ℝ) (H : Bool → ℝ → ℝ) (π : PriceR ℝ)
    (hloc : LocalOk o X H π) (A : Finset E) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) (b : B)
    (hrec : recN net b = 0)
    (hrev : ¬ IsOII net A b → ∀ e ∈ freeOut net A b, ∀ f ∈ freeIn net A b,
      revExtra net (fun b => topoFactor (blockMu o net b) h) θ A b e f = 0)
    (hrev2 : IsOII net A b → ∀ e ∈ freeOut net A b, ∀ f ∈ freeIn net A b, ∀ f' ∈ freeIn net A b,
      f ≠ f' → ∀ u v, u = revExtra net (fun b => topoFactor (blockMu o net b) h) θ A b e f →
        v = revExtra net (fun b => topoFactor (blockMu o net b) h) θ A b e f' → 0 ≤ u ∧ 0 ≤ v ∧
        ((u = 0 ∧ v ≤ 1/3) ∨ (u ≤ 1/3 ∧ v = 0) ∨ (u ≤ 53/400 ∧ v ≤ 53/400))) :
    0 ≤ priceSlack o net h θ H π A y b := by
  have hout := block_out_le net b
  have htot := block_incidence_le net b
  rw [← card_free_out net A] at hout htot
  rw [← card_free_in net A] at htot
  have hpr := card_private net A b
  have hdef := defII_term_nonneg (o := o) net h h0 h1 A y hy b
  have hfs := freeShared_port net A b
  have hmuF := blockMu_full (o := o) net A b
  have hmuN := blockMu_notFull (o := o) net A b
  rw [priceSlack_eq, hrec]
  have hct : isCT net A b = decide (pinOut net A b = 1 ∧ pinIn net A b = 0 ∧
    (freeOut net A b).card = 1 ∧ (freeIn net A b).card = 1) := rfl
  generalize hk : pinOut net A b = k at *
  generalize hl : pinIn net A b = l at *
  generalize hks : pinShared net A b = ks at *
  generalize hos : freeShared net A b = os at *
  have hlab : ∀ l', isCT net A b = l' → π.lab l' = if l' then π.v1 else π.v0 := fun _ _ => rfl
  rcases Nat.lt_or_ge 0 (freeOut net A b).card with ho | ho
  swap
  · -- no free output
    have hO : freeOut net A b = ∅ := Finset.card_eq_zero.1 (by omega)
    have hc : isCT net A b = false := by rw [hct, hO]; simp
    have hos0 : os = 0 := by rw [hfs, hO, Finset.sum_empty]
    have hz := hloc.zero k l ks (freeIn net A b).card (by omega) (by omega) (by omega) (by omega)
    have hH : 0 ≤ ∑ e ∈ freeIn net A b, H false (y e) :=
      Finset.sum_nonneg fun e _ => hloc.nonneg false _ (hy e)
    rw [hc, hO, hos0]
    simp only [Finset.card_empty, Finset.sum_empty, add_zero, mul_zero, sub_zero]
    simp only [PriceR.lab, Bool.false_eq_true, ite_false]
    linarith
  rcases Nat.lt_or_ge (freeOut net A b).card 2 with ho2 | ho2
  · obtain ⟨e, hO⟩ := Finset.card_eq_one.1 (show (freeOut net A b).card = 1 by omega)
    have ho1 : (freeOut net A b).card = 1 := by omega
    rw [hO, Finset.sum_singleton] at hfs
    rcases Nat.lt_or_ge 0 (freeIn net A b).card with hi | hi
    swap
    · -- one output, no input
      have hI : freeIn net A b = ∅ := Finset.card_eq_zero.1 (by omega)
      have hz := hloc.one (port net A e) k l ks (by omega) (by omega) (by omega) (y e) (hy e)
      rw [hI, hO, hfs]
      simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_singleton, Finset.sum_empty,
        Nat.cast_zero, zero_mul, mul_zero, Finset.erase_singleton, sub_zero, add_zero]
      simp only [LocalOk.pv] at hz
      linarith
    rcases Nat.lt_or_ge (freeIn net A b).card 2 with hi2 | hi2
    · obtain ⟨f, hI⟩ := Finset.card_eq_one.1 (show (freeIn net A b).card = 1 by omega)
      have hi1 : (freeIn net A b).card = 1 := by omega
      have hr := hrev (fun hh => by have := hh.2; omega) e (by simp [hO]) f (by simp [hI])
      have hyy := mul_nonneg (hy e) (hy f)
      rcases Nat.lt_or_ge 0 k with hk0 | hk0
      · -- pinned output: full block
        have hk1 : k = 1 := by omega
        have hl0 : l = 0 := by omega
        have hc : isCT net A b = true := by rw [hct]; simp [hk1, hl0, ho1, hi1]
        have hmu := hmuF (by omega) (by omega)
        obtain ⟨s, hs⟩ : ∃ s : Bool, ks = s.toNat := by
          rcases Nat.lt_or_ge 0 ks with h' | h'
          · exact ⟨true, by simp; omega⟩
          · exact ⟨false, by simp; omega⟩
        have hz := hloc.oneC s (port net A e) (y e) (y f) (hy e) (hy f)
        have hco := excOI_10_le (o := o) h0 hX hX1 (ks + os)
        rw [hc, hI, hO, hmu, hk1, hl0]
        rw [hfs, hs] at hco ⊢
        simp only [Finset.card_singleton, Finset.sum_singleton, Finset.sum_empty, hr,
          Nat.cast_one, one_mul, mul_zero, Finset.erase_singleton, sub_zero, add_zero, mul_one]
        simp only [LocalOk.pv] at hz
        have := mul_le_mul_of_nonneg_right hco hyy
        simp only [PriceR.lab, ite_true]
        linarith
      · have hk1 : k = 0 := by omega
        have hc : isCT net A b = false := by rw [hct]; simp [hk1]
        have hmu := hmuN (Or.inl (by omega))
        obtain ⟨t, ht⟩ : ∃ t : Bool, l = t.toNat := by
          rcases Nat.lt_or_ge 0 l with h' | h'
          · exact ⟨true, by simp; omega⟩
          · exact ⟨false, by simp; omega⟩
        have hks0 : ks = 0 := by omega
        have hz := hloc.oneT t (port net A e) (y e) (y f) (hy e) (hy f)
        have hco : excOI (topoFactor (1/2) h) 0 t.toNat ≤ (cT X t : ℚ) := by
          cases t
          · exact excOI_T0_le h0 hX hX1
          · exact excOI_T1_le h0 hX hX1 h1
        rw [hc, hI, hO, hmu, hk1, ht, hfs, hks0]
        simp only [Finset.card_singleton, Finset.sum_singleton, Finset.sum_empty, hr,
          Nat.cast_one, one_mul, mul_zero, Finset.erase_singleton, sub_zero, add_zero, mul_one]
        simp only [LocalOk.pv] at hz
        have := mul_le_mul_of_nonneg_right hco hyy
        simp only [PriceR.lab, Bool.false_eq_true, ite_false]
        linarith
    · -- two free inputs
      have hi3 : (freeIn net A b).card = 2 := by omega
      obtain ⟨f, f', hne, hI⟩ := Finset.card_eq_two.1 hi3
      have hk1 : k = 0 := by omega
      have hl0 : l = 0 := by omega
      have hks0 : ks = 0 := by omega
      have hc : isCT net A b = false := by rw [hct]; simp [hk1]
      have hmu := hmuN (Or.inl (by omega))
      obtain ⟨x0, x1⟩ := timeX_bounds h h0 h1
      obtain ⟨u0, v0, huv⟩ := hrev2 ⟨ho1, hi3⟩ e (by simp [hO]) f (by simp [hI]) f' (by simp [hI])
        hne _ _ rfl rfl
      have hz := hloc.oii (port net A e) (y e) (y f) (y f') (hy e) (hy f) (hy f')
      have hs := oii_scalar (timeX h) _ _ (y e) (y f) (y f') x0 x1 (hy e) (hy f) (hy f') u0 v0 huv
      rw [hc, hI, hO, hmu, hk1, hl0, hfs, hks0, excOI_00 _ _ h0, defII_00 _ _ h0, pair_sum y f f' hne]
      rw [Finset.card_pair hne, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
        Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, Finset.card_singleton,
        Finset.sum_pair hne, Finset.sum_pair hne]
      simp only [LocalOk.pv] at hz
      simp only [PriceR.lab, Bool.false_eq_true, ite_false]
      push_cast
      nlinarith
  · -- two free outputs
    have ho3 : (freeOut net A b).card = 2 := by omega
    obtain ⟨e, e', hne, hO⟩ := Finset.card_eq_two.1 ho3
    have hk1 : k = 0 := by omega
    have hks0 : ks = 0 := by omega
    have hc : isCT net A b = false := by rw [hct]; simp [hk1]
    rw [hO, Finset.sum_pair hne] at hfs
    have hyy := mul_nonneg (hy e) (hy e')
    rcases Nat.lt_or_ge 0 (freeIn net A b).card with hi | hi
    · obtain ⟨f, hI⟩ := Finset.card_eq_one.1 (show (freeIn net A b).card = 1 by omega)
      have hi1 : (freeIn net A b).card = 1 := by omega
      have hl0 : l = 0 := by omega
      have hmu := hmuF (by omega) (by omega)
      have hno : ¬ IsOII net A b := fun hh => by have := hh.1; omega
      have hr := hrev hno e (by simp [hO]) f (by simp [hI])
      have hr' := hrev hno e' (by simp [hO]) f (by simp [hI])
      have hz := hloc.twoA (port net A e) (port net A e') (y e) (y e') (y f) (hy e) (hy e') (hy f)
      have hco := excOI_00_le (o := o) h0 hX hX1 (ks + os)
      rw [hc, hI, hO, hmu, hk1, hl0, excOO_00, pair_sum y e e' hne]
      rw [hfs, hks0, Nat.zero_add] at hco ⊢
      rw [Finset.card_pair hne, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
      simp only [Finset.card_singleton, Finset.sum_singleton, Finset.sum_empty, hr, hr',
          Nat.cast_one, one_mul, mul_zero, Finset.erase_singleton, add_zero, mul_one]
      simp only [LocalOk.pv] at hz
      have := mul_le_mul_of_nonneg_right hco (mul_nonneg (add_nonneg (hy e) (hy e')) (hy f))
      simp only [PriceR.lab, Bool.false_eq_true, ite_false]
      linarith
    · have hI : freeIn net A b = ∅ := Finset.card_eq_zero.1 (by omega)
      rcases Nat.lt_or_ge 0 l with hl0 | hl0
      · have hl1 : l = 1 := by omega
        have hmu := hmuF (by omega) (by rw [hI]; simp [hl1])
        have hz := hloc.twoB (port net A e) (port net A e') (y e) (y e') (hy e) (hy e')
        have hco := excOO_01_le (o := o) h0 hX hX1 (ks + os)
        rw [hc, hI, hO, hmu, hk1, hl1, pair_sum y e e' hne]
        rw [hfs, hks0, Nat.zero_add] at hco ⊢
        rw [Finset.card_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
        simp only [Finset.card_empty, Finset.sum_empty, Finset.sum_const_zero, Nat.cast_zero,
          zero_mul, mul_zero, sub_zero, add_zero]
        simp only [LocalOk.pv] at hz
        have := mul_le_mul_of_nonneg_right hco hyy
        linarith
      · have hl1 : l = 0 := by omega
        have hz := hloc.two (port net A e) (port net A e') (y e) (y e') (hy e) (hy e')
        rw [hc, hI, hO, hk1, hl1, excOO_00, pair_sum y e e' hne, hfs, hks0]
        rw [Finset.card_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
        simp only [Finset.card_empty, Finset.sum_empty, Finset.sum_const_zero, Nat.cast_zero,
          zero_mul, mul_zero, sub_zero, add_zero]
        simp only [LocalOk.pv] at hz
        linarith

end PoissonReserve.Paper1
