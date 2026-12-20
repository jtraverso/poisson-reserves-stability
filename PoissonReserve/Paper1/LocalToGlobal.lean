module

public import PoissonReserve.Paper1.CapacityStep
public import PoissonReserve.GlobalConditionalBudget

/-!
# P3: from local block inequalities to a global capacity

`blockArray net c g` is a product of local factors `g b k l` in the pinned counts. Its
conditional matrix is bounded below by a sum of block matrices. Each shared edge carries the
potential of its receiver, added at the receiver and subtracted at the source; these terms
telescope. Reverse pairs are handled by an involution `σ` of the blocks: it suffices that
`S_b + S_{σ b} ≥ 0`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open R019 R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- Pinned outputs and inputs of a block. -/
def pinOut (net : RedirectionIncidence E B) (A : Finset E) (b : B) : ℕ :=
  (outgoingEdges net.source A b).card
def pinIn (net : RedirectionIncidence E B) (A : Finset E) (b : B) : ℕ :=
  (incomingEdges net.requester A b).card

def blockArray (net : RedirectionIncidence E B) (c : ℝ) (g : B → ℕ → ℕ → ℝ) (A : Finset E) : ℝ :=
  c ^ A.card * ∏ b, g b (pinOut net A b) (pinIn net A b)

/-- Excesses of a local factor: output-output, output-input, and the input-input deficit. -/
def excOO (g : ℕ → ℕ → ℝ) (k l : ℕ) : ℝ := g (k+2) l * g k l / (g (k+1) l * g (k+1) l) - 1
def excOI (g : ℕ → ℕ → ℝ) (k l : ℕ) : ℝ := g (k+1) (l+1) * g k l / (g (k+1) l * g k (l+1)) - 1
def defII (g : ℕ → ℕ → ℝ) (k l : ℕ) : ℝ := 1 - g k (l+2) * g k l / (g k (l+1) * g k (l+1))

def blockRho (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (A : Finset E) (e f : E)
    (b : B) : ℝ :=
  g b (pinOut net (insert e (insert f A)) b) (pinIn net (insert e (insert f A)) b) *
      g b (pinOut net A b) (pinIn net A b) /
    (g b (pinOut net (insert e A) b) (pinIn net (insert e A) b) *
      g b (pinOut net (insert f A) b) (pinIn net (insert f A) b))

/-- Positivity of the local factors on realized counts. -/
def PositiveFactors (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) : Prop :=
  ∀ (A : Finset E) (b : B), 0 < g b (pinOut net A b) (pinIn net A b)

theorem condRatio_blocks (net : RedirectionIncidence E B) (c : ℝ) (hc : 0 < c)
    (g : B → ℕ → ℕ → ℝ) (hg : PositiveFactors net g) (A : Finset E) (e f : E)
    (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) :
    condRatio (blockArray net c g) A e f = ∏ b, blockRho net g A e f b := by
  have he' : e ∉ insert f A := by simp [he, hef]
  have hp : ∀ S : Finset E, (∏ b, g b (pinOut net S b) (pinIn net S b)) ≠ 0 := fun S =>
    (Finset.prod_pos fun b _ => hg S b).ne'
  simp only [condRatio, blockArray, blockRho, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.card_insert_of_notMem he', Finset.card_insert_of_notMem hf,
    Finset.card_insert_of_notMem he]
  have h1 := hp (insert e A)
  have h2 := hp (insert f A)
  have h3 := hc.ne'
  field_simp
  ring

omit [Fintype E] [Fintype B] in
theorem pinOut_insert (net : RedirectionIncidence E B) (A : Finset E) (e : E) (he : e ∉ A)
    (b : B) : pinOut net (insert e A) b = pinOut net A b + if net.source e = b then 1 else 0 :=
  outgoing_insert_count net A e he b

omit [Fintype E] [Fintype B] in
theorem pinIn_insert (net : RedirectionIncidence E B) (A : Finset E) (e : E) (he : e ∉ A)
    (b : B) :
    pinIn net (insert e A) b = pinIn net A b + if net.requester e = some b then 1 else 0 :=
  incoming_insert_count net A e he b

omit [Fintype E] [Fintype B] in
theorem blockRho_symm (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (A : Finset E)
    (e f : E) (b : B) : blockRho net g A e f b = blockRho net g A f e b := by
  simp only [blockRho, Finset.insert_comm e f A]
  rw [mul_comm (g b (pinOut net (insert e A) b) _)]

omit [Fintype E] [Fintype B] in
theorem blockRho_inactive (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ)
    (hg : PositiveFactors net g) (A : Finset E) (e f : E) (he : e ∉ A) (hef : e ≠ f) (b : B)
    (hs : net.source e ≠ b) (hr : net.requester e ≠ some b) : blockRho net g A e f b = 1 := by
  have he' : e ∉ insert f A := by simp [he, hef]
  have h1 := (hg A b).ne'
  have h2 := (hg (insert f A) b).ne'
  simp only [blockRho, pinOut_insert net _ e he', pinIn_insert net _ e he',
    pinOut_insert net _ e he, pinIn_insert net _ e he, hs, hr, ite_false, add_zero]
  field_simp

/-- Block matrix at `b`. A reverse partner contributes the product of both excesses, split by
the weights `θ`. -/
def blockEntry (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (θ : B → B → ℝ)
    (A : Finset E) (b : B) (e f : E) : ℝ :=
  let oi := fun b => excOI (g b) (pinOut net A b) (pinIn net A b)
  if net.source e = b ∧ net.source f = b then -excOO (g b) (pinOut net A b) (pinIn net A b)
  else if net.source e = b ∧ net.requester f = some b then
    -(oi b * (1 + if net.requester e = some (net.source f) then θ b (net.source f) *
      oi (net.source f) else 0))
  else if net.requester e = some b ∧ net.source f = b then
    -(oi b * (1 + if net.requester f = some (net.source e) then θ b (net.source e) *
      oi (net.source e) else 0))
  else if net.requester e = some b ∧ net.requester f = some b then
    defII (g b) (pinOut net A b) (pinIn net A b)
  else 0

/-- Sign conditions on realized configurations. -/
structure SignedFactors (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (A : Finset E) :
    Prop where
  oo : ∀ b, 0 ≤ excOO (g b) (pinOut net A b) (pinIn net A b) ∨
    ∀ e ∉ A, ∀ f ∉ A, e ≠ f → ¬ (net.source e = b ∧ net.source f = b)
  ii : ∀ b, 0 ≤ defII (g b) (pinOut net A b) (pinIn net A b) ∨
    ∀ e ∉ A, ∀ f ∉ A, e ≠ f → ¬ (net.requester e = some b ∧ net.requester f = some b)

omit [Fintype E] [Fintype B] in
theorem blockRho_OO (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (A : Finset E)
    (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) (b : B) (h1 : net.source e = b)
    (h2 : net.source f = b) :
    blockRho net g A e f b = 1 + excOO (g b) (pinOut net A b) (pinIn net A b) := by
  have he' : e ∉ insert f A := by simp [he, hef]
  have r1 : net.requester e ≠ some b := by simpa [h1] using net.noLoop e
  have r2 : net.requester f ≠ some b := by simpa [h2] using net.noLoop f
  simp only [blockRho, pinOut_insert net _ e he', pinIn_insert net _ e he',
    pinOut_insert net _ e he, pinIn_insert net _ e he, pinOut_insert net _ f hf,
    pinIn_insert net _ f hf, h1, h2, r1, r2, ite_true, ite_false, add_zero, excOO, add_assoc]
  ring

omit [Fintype E] [Fintype B] in
theorem blockRho_OI (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (A : Finset E)
    (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) (b : B) (h1 : net.source e = b)
    (h2 : net.requester f = some b) :
    blockRho net g A e f b = 1 + excOI (g b) (pinOut net A b) (pinIn net A b) := by
  have he' : e ∉ insert f A := by simp [he, hef]
  have r1 : net.requester e ≠ some b := by simpa [h1] using net.noLoop e
  have r2 : net.source f ≠ b := fun h => net.noLoop f (by rw [h]; exact h2)
  simp only [blockRho, pinOut_insert net _ e he', pinIn_insert net _ e he',
    pinOut_insert net _ e he, pinIn_insert net _ e he, pinOut_insert net _ f hf,
    pinIn_insert net _ f hf, h1, h2, r1, r2, ite_true, ite_false, add_zero, excOI]
  ring

omit [Fintype E] [Fintype B] in
theorem blockRho_II (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (A : Finset E)
    (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) (b : B) (h1 : net.requester e = some b)
    (h2 : net.requester f = some b) :
    blockRho net g A e f b = 1 - defII (g b) (pinOut net A b) (pinIn net A b) := by
  have he' : e ∉ insert f A := by simp [he, hef]
  have r1 : net.source e ≠ b := fun h => net.noLoop e (by rw [h]; exact h1)
  have r2 : net.source f ≠ b := fun h => net.noLoop f (by rw [h]; exact h2)
  simp only [blockRho, pinOut_insert net _ e he', pinIn_insert net _ e he',
    pinOut_insert net _ e he, pinIn_insert net _ e he, pinOut_insert net _ f hf,
    pinIn_insert net _ f hf, h1, h2, r1, r2, ite_true, ite_false, add_zero, defII, add_assoc]
  ring

omit [Fintype E] [Fintype B] in
theorem blockEntry_symm (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (θ : B → B → ℝ)
    (A : Finset E) (b : B) (e f : E) :
    blockEntry net g θ A b e f = blockEntry net g θ A b f e := by
  have l1 : net.source e = b → net.requester e ≠ some b := fun h => by simpa [h] using net.noLoop e
  have l2 : net.source f = b → net.requester f ≠ some b := fun h => by simpa [h] using net.noLoop f
  unfold blockEntry
  by_cases a1 : net.source e = b <;> by_cases a2 : net.source f = b <;>
    by_cases a3 : net.requester e = some b <;> by_cases a4 : net.requester f = some b <;>
    simp_all

omit [Fintype E] [Fintype B] in
theorem blockEntry_inactive (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ)
    (θ : B → B → ℝ) (A : Finset E) (b : B) (e f : E) (h1 : net.source e ≠ b)
    (h2 : net.requester e ≠ some b) : blockEntry net g θ A b e f = 0 := by
  simp [blockEntry, h1, h2]

/-- **Pair comparison.** The conditional matrix dominates the sum of the block matrices. -/
theorem blockEntry_sum_le (net : RedirectionIncidence E B) (c : ℝ) (hc : 0 < c)
    (g : B → ℕ → ℕ → ℝ) (hg : PositiveFactors net g) (θ : B → B → ℝ)
    (hθ : ∀ b b', b ≠ b' → θ b b' + θ b' b = 1) (A : Finset E) (hs : SignedFactors net g A)
    (e f : E) (he : e ∉ A) (hf : f ∉ A) (hef : e ≠ f) :
    (∑ b, blockEntry net g θ A b e f) ≤ 1 - condRatio (blockArray net c g) A e f := by
  rw [condRatio_blocks net c hc g hg A e f he hf hef]
  set s := net.source e with hse
  cases hre : net.requester e with
  | none =>
    have e1 : (∑ b, blockEntry net g θ A b e f) = blockEntry net g θ A s e f :=
      Finset.sum_eq_single s (fun b _ hb => blockEntry_inactive net g θ A b e f (Ne.symm hb)
        (by simp [hre])) (by simp)
    have e2 : (∏ b, blockRho net g A e f b) = blockRho net g A e f s :=
      Finset.prod_eq_single s (fun b _ hb => blockRho_inactive net g hg A e f he hef b
        (Ne.symm hb) (by simp [hre])) (by simp)
    rw [e1, e2]
    by_cases a2 : net.source f = s
    · rw [blockRho_OO net g A e f he hf hef s hse.symm a2]
      simp [blockEntry, ← hse, a2]
    · by_cases a4 : net.requester f = some s
      · rw [blockRho_OI net g A e f he hf hef s hse.symm a4]
        simp [blockEntry, ← hse, a2, a4, hre]
      · rw [blockRho_symm, blockRho_inactive net g hg A f e hf hef.symm s a2 a4]
        simp [blockEntry, a2, a4]
  | some t =>
    have hst : s ≠ t := fun h => net.noLoop e (by rw [hre, ← hse, h])
    have e1 : (∑ b, blockEntry net g θ A b e f) =
        blockEntry net g θ A s e f + blockEntry net g θ A t e f := by
      rw [← Finset.sum_pair (f := fun b => blockEntry net g θ A b e f) hst]
      refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      exact blockEntry_inactive net g θ A b e f (Ne.symm hb.1)
        (by rw [hre]; simpa using Ne.symm hb.2)
    have e2 : (∏ b, blockRho net g A e f b) =
        blockRho net g A e f s * blockRho net g A e f t := by
      rw [← Finset.prod_pair (f := fun b => blockRho net g A e f b) hst]
      refine (Finset.prod_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      exact blockRho_inactive net g hg A e f he hef b (Ne.symm hb.1)
        (by rw [hre]; simpa using Ne.symm hb.2)
    rw [e1, e2]
    have noS : ∀ b, net.source f = b → net.requester f ≠ some b := fun b h => by
      simpa [h] using net.noLoop f
    -- factor at the source of `e`
    by_cases a2 : net.source f = s
    · have a2t : net.source f ≠ t := fun h => hst (a2.symm.trans h)
      rw [blockRho_OO net g A e f he hf hef s hse.symm a2]
      have hoo := (hs.oo s).resolve_right fun h => h e he f hf hef ⟨hse.symm, a2⟩
      have b1 : blockEntry net g θ A s e f =
          -excOO (g s) (pinOut net A s) (pinIn net A s) := by simp [blockEntry, ← hse, a2]
      rw [b1]
      by_cases a5 : net.requester f = some t
      · rw [blockRho_II net g A e f he hf hef t hre a5]
        have hii := (hs.ii t).resolve_right fun h => h e he f hf hef ⟨hre, a5⟩
        have b2 : blockEntry net g θ A t e f =
            defII (g t) (pinOut net A t) (pinIn net A t) := by
          simp [blockEntry, ← hse, hst, a2t, hre, a5]
        rw [b2]
        nlinarith [mul_nonneg hoo hii]
      · rw [blockRho_symm net g A e f t, blockRho_inactive net g hg A f e hf hef.symm t a2t a5]
        have b2 : blockEntry net g θ A t e f = 0 := by
          simp [blockEntry, ← hse, hst, a2t, a5]
        rw [b2]; linarith
    · by_cases a4 : net.requester f = some s
      · have a5 : net.requester f ≠ some t := by rw [a4]; simpa using hst
        rw [blockRho_OI net g A e f he hf hef s hse.symm a4]
        by_cases a3 : net.source f = t
        · rw [blockRho_symm net g A e f t, blockRho_OI net g A f e hf he hef.symm t a3 hre]
          have b1 : blockEntry net g θ A s e f =
              -(excOI (g s) (pinOut net A s) (pinIn net A s) *
                (1 + θ s t * excOI (g t) (pinOut net A t) (pinIn net A t))) := by
            simp [blockEntry, ← hse, a4, hre, a3, hst.symm]
          have b2 : blockEntry net g θ A t e f =
              -(excOI (g t) (pinOut net A t) (pinIn net A t) *
                (1 + θ t s * excOI (g s) (pinOut net A s) (pinIn net A s))) := by
            simp [blockEntry, ← hse, a4, hre, a3, hst]
          rw [b1, b2]
          have h := hθ s t hst
          have h' : θ t s = 1 - θ s t := by linarith
          rw [h']
          apply le_of_eq; ring
        · rw [blockRho_symm net g A e f t, blockRho_inactive net g hg A f e hf hef.symm t a3 a5]
          have b1 : blockEntry net g θ A s e f =
              -excOI (g s) (pinOut net A s) (pinIn net A s) := by
            have : ¬ t = net.source f := fun h => a3 h.symm
            simp [blockEntry, ← hse, a2, a4, hre, this]
          have b2 : blockEntry net g θ A t e f = 0 := by
            simp [blockEntry, ← hse, hst, a3, a5]
          rw [b1, b2]; linarith
      · have b1 : blockEntry net g θ A s e f = 0 := by
          rw [blockEntry_symm]; exact blockEntry_inactive net g θ A s f e a2 a4
        rw [b1, blockRho_symm net g A e f s,
          blockRho_inactive net g hg A f e hf hef.symm s a2 a4, zero_add, one_mul]
        by_cases a3 : net.source f = t
        · rw [blockRho_symm net g A e f t, blockRho_OI net g A f e hf he hef.symm t a3 hre]
          have b2 : blockEntry net g θ A t e f =
              -excOI (g t) (pinOut net A t) (pinIn net A t) := by
            simp [blockEntry, ← hse, hst, a3, hre, a4]
          rw [b2]; linarith
        · by_cases a5 : net.requester f = some t
          · rw [blockRho_II net g A e f he hf hef t hre a5]
            have b2 : blockEntry net g θ A t e f =
                defII (g t) (pinOut net A t) (pinIn net A t) := by
              simp [blockEntry, ← hse, hst, a3, hre, a5]
            rw [b2]; linarith
          · rw [blockRho_symm net g A e f t,
              blockRho_inactive net g hg A f e hf hef.symm t a3 a5]
            have b2 : blockEntry net g θ A t e f = 0 := by
              rw [blockEntry_symm]; exact blockEntry_inactive net g θ A t f e a3 a5
            rw [b2]; linarith

/-- Potential charged to an output: that of its receiver, zero on private edges. -/
def outPotential (net : RedirectionIncidence E B) (pot : B → ℝ → ℝ) (y : E → ℝ) (e : E) : ℝ :=
  match net.requester e with
  | none => 0
  | some b => pot b (y e)

/-- Local slack of a block with budget `P`. -/
def blockSlack (net : RedirectionIncidence E B) (g : B → ℕ → ℕ → ℝ) (θ : B → B → ℝ)
    (pot : B → ℝ → ℝ) (P : B → ℝ) (A : Finset E) (y : E → ℝ) (b : B) : ℝ :=
  P b + (∑ e ∈ Aᶜ with net.source e = b, (y e ^ 2 - 2 * y e - outPotential net pot y e)) +
    (∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ.erase e, y e * blockEntry net g θ A b e f * y f) +
    ∑ e ∈ Aᶜ with net.requester e = some b, pot b (y e)

/-- A completed square on the nonnegative orthant is a capacity. -/
theorem capacity_of_completed (q : Finset E → ℝ) (A : Finset E) (K : ℝ) (hK : 0 < K)
    (h : ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → 2 * (∑ e ∈ Aᶜ, y e) ≤ K + condForm q A y) :
    Capacity q A K := by
  intro y hy
  set S := ∑ e ∈ Aᶜ, y e with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => hy e
  have hsc : ∀ t : ℝ, 0 ≤ t → 2 * t * S ≤ K + t ^ 2 * condForm q A y := fun t ht => by
    have h1 := h (fun e => t * y e) fun e => mul_nonneg ht (hy e)
    have h2 : condForm q A (fun e => t * y e) = t ^ 2 * condForm q A y := by
      simp only [condForm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    rw [h2, ← Finset.mul_sum] at h1
    linarith
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    have hQ : 0 ≤ condForm q A y := by
      by_contra hn
      push Not at hn
      set Q := condForm q A y with hQd
      have h3 := hsc (K / (-Q) + 1) (by have := div_pos hK (neg_pos.2 hn); linarith)
      rw [← h0, mul_zero] at h3
      have h4 : K / (-Q) * (-Q) = K := div_mul_cancel₀ _ (neg_pos.2 hn).ne'
      have h5 := div_pos hK (neg_pos.2 hn)
      nlinarith [mul_pos h5 (neg_pos.2 hn), mul_pos (mul_pos h5 h5) (neg_pos.2 hn)]
    nlinarith [mul_nonneg hK.le hQ]
  · have h3 := hsc (K / S) (div_nonneg hK.le h0.le)
    have h4 : 2 * (K / S) * S = 2 * K := by field_simp
    have h5 : K ≤ (K / S) ^ 2 * condForm q A y := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg S)
    have h7 : (K / S) ^ 2 * condForm q A y * S ^ 2 = K * (K * condForm q A y) := by field_simp
    rw [h7] at h6
    exact le_of_mul_le_mul_left h6 hK

omit [Fintype E] in
theorem sum_over_sources [Fintype E] (net : RedirectionIncidence E B) (U : Finset E) (φ : E → ℝ) :
    (∑ b, ∑ e ∈ U with net.source e = b, φ e) = ∑ e ∈ U, φ e :=
  Finset.sum_fiberwise U net.source φ

omit [Fintype E] in
/-- Potentials telescope. -/
theorem potentials_telescope [Fintype E] (net : RedirectionIncidence E B) (pot : B → ℝ → ℝ)
    (U : Finset E) (y : E → ℝ) :
    (∑ b, ∑ e ∈ U with net.requester e = some b, pot b (y e)) =
      ∑ e ∈ U, outPotential net pot y e := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold outPotential
  cases h : net.requester e with
  | none => simp
  | some c => simp

/-- **Local to global.** Budgets summing to at most `K` and nonnegative slacks on the orbits of
an involution give the capacity `K`. -/
theorem capacity_of_slacks (net : RedirectionIncidence E B) (c : ℝ) (hc : 0 < c)
    (g : B → ℕ → ℕ → ℝ) (hg : PositiveFactors net g) (θ : B → B → ℝ)
    (hθ : ∀ b b', b ≠ b' → θ b b' + θ b' b = 1) (A : Finset E) (hs : SignedFactors net g A)
    (pot : B → ℝ → ℝ) (P : B → ℝ) (K : ℝ) (hK : 0 < K) (hP : (∑ b, P b) ≤ K)
    (σ : B → B) (hσ : ∀ b, σ (σ b) = b)
    (hslack : ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → ∀ b,
      0 ≤ blockSlack net g θ pot P A y b + blockSlack net g θ pot P A y (σ b)) :
    Capacity (blockArray net c g) A K := by
  refine capacity_of_completed _ A K hK fun y hy => ?_
  have hsum : 0 ≤ ∑ b, blockSlack net g θ pot P A y b := by
    have h1 : 0 ≤ ∑ b, (blockSlack net g θ pot P A y b + blockSlack net g θ pot P A y (σ b)) :=
      Finset.sum_nonneg fun b _ => hslack y hy b
    have h2 : (∑ b, blockSlack net g θ pot P A y (σ b)) = ∑ b, blockSlack net g θ pot P A y b :=
      Equiv.sum_comp (⟨σ, σ, hσ, hσ⟩ : B ≃ B) _
    rw [Finset.sum_add_distrib, h2] at h1
    linarith
  have hform : (∑ e ∈ Aᶜ, y e ^ 2) +
      (∑ b, ∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ.erase e, y e * blockEntry net g θ A b e f * y f) ≤
        condForm (blockArray net c g) A y := by
    have h3 : (∑ b, ∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ.erase e, y e * blockEntry net g θ A b e f * y f) =
        ∑ e ∈ Aᶜ, ∑ f ∈ Aᶜ.erase e, y e * (∑ b, blockEntry net g θ A b e f) * y f := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h3, ← Finset.sum_add_distrib, condForm]
    refine Finset.sum_le_sum fun e he => ?_
    rw [← Finset.add_sum_erase _ _ he]
    have h4 : y e * condMatrix (blockArray net c g) A e e * y e = y e ^ 2 := by
      simp [condMatrix]; ring
    rw [h4]
    refine add_le_add le_rfl (Finset.sum_le_sum fun f hf => ?_)
    have hne := Finset.ne_of_mem_erase hf
    have h5 := blockEntry_sum_le net c hc g hg θ hθ A hs e f (Finset.mem_compl.1 he)
      (Finset.mem_compl.1 (Finset.mem_of_mem_erase hf)) hne.symm
    rw [condMatrix, ite_eq_right hne.symm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (hy e)) (hy f)
  simp only [blockSlack, Finset.sum_add_distrib] at hsum
  rw [sum_over_sources, potentials_telescope] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

end PoissonReserve.Paper1
