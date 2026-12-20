module

public import PoissonReserve.Paper1.Gamma2Local
public import Mathlib.Data.Fintype.BigOperators

/-!
# γ₂(V) = 58/(553 s): the quadratic form of the majorant pair ratios

Abstract incidence data: every edge `e` has a source block `src e` and possibly a requesting
block `dst e ≠ some (src e)`; every block has at most two outgoing edges and at most three
incidences.  The majorant pair ratio `zbar` (factors `3/2`, `9/8`, and `1` for two inputs of a
block) dominates the exact `V_h` pair ratio for every `h ∈ [0,1]` (see `Gamma2`).

Main result (`zbar_quadratic_bound`): for every nonnegative load `x`,
`∑_{e ≠ f} zbar(e,f) x_e x_f ≤ (1 - (58/553)/s) (∑ x)²`, with `s = |B|`.

Proof (R028 §3, nonnegative form): with `D₀ = 553/58` and the potential `Hp`,
`D₀ s + Q(x) - 2 ∑ x = ∑_a β_a + ∑_{private e} Hp(x_e)`, where `β_a` is a local block
expression; each unpaired block has `β_a ≥ 0` (`local_two_one`, `local_one_two`), and the two
blocks of a reverse pair have `β_a + β_b ≥ 0` (`local_cluster`, `local_parallel`).
Scaling `x ↦ t x` gives `Q(x) ≥ (∑ x)²/(D₀ s)`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.Gamma2

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- Outgoing edges of block `a`. -/
def Out (src : E → B) (a : B) : Finset E := Finset.univ.filter (fun e => src e = a)
/-- Incoming (requested) edges of block `a`. -/
def Inc (dst : E → Option B) (a : B) : Finset E := Finset.univ.filter (fun e => dst e = some a)

/-- The majorant pair ratio: `3/2` for two outputs of a block, `9/8` for an output and an input
of a block, `1` otherwise (in particular for two inputs of a block). -/
def zbar (src : E → B) (dst : E → Option B) (e f : E) : ℝ :=
  (if src f = src e then 3/2 else if dst f = some (src e) then 9/8 else 1) *
    (if dst e = some (src f) then 9/8 else 1)

/-- The excess `zbar - 1`, split by incidence type. -/
def kap (src : E → B) (dst : E → Option B) (e f : E) : ℝ :=
  (if src e = src f ∧ e ≠ f then 1/2 else 0) + (if dst f = some (src e) then 1/8 else 0) +
    (if dst e = some (src f) then 1/8 else 0) +
    (if dst f = some (src e) ∧ dst e = some (src f) then 1/64 else 0)

omit [Fintype E] [Fintype B] in
theorem zbar_eq (src : E → B) (dst : E → Option B) (hloop : ∀ e, dst e ≠ some (src e))
    (e f : E) (hef : e ≠ f) : zbar src dst e f = 1 + kap src dst e f := by
  unfold zbar kap
  by_cases hs : src f = src e
  · have h1 : ¬ dst f = some (src e) := by rw [← hs]; exact hloop f
    have h2 : ¬ dst e = some (src f) := by rw [hs]; exact hloop e
    have h3 := hloop e
    have h4 := hloop f
    simp [hs, h1, h2, h3, h4, hef]; norm_num
  · have hs' : ¬ (src e = src f ∧ e ≠ f) := fun h => hs h.1.symm
    rw [ite_eq_right_iff.mpr (fun h => absurd h hs), ite_eq_right_iff.mpr (fun h => absurd h hs')]
    by_cases h1 : dst f = some (src e) <;> by_cases h2 : dst e = some (src f) <;>
      simp [h1, h2] <;> norm_num

omit [Fintype E] [Fintype B] in
theorem kap_self (src : E → B) (dst : E → Option B) (hloop : ∀ e, dst e ≠ some (src e))
    (e : E) : kap src dst e e = 0 := by
  unfold kap; simp [hloop e]

/-! ## Block sums -/

section Sums
variable (src : E → B) (dst : E → Option B) (x : E → ℝ)

def SO (a : B) : ℝ := ∑ e ∈ Out src a, x e
def SO2 (a : B) : ℝ := ∑ e ∈ Out src a, x e ^ 2
def SI (a : B) : ℝ := ∑ e ∈ Inc dst a, x e
/-- Reverse-pair products seen from block `a`. -/
def Rv (a : B) : ℝ :=
  ∑ e ∈ Out src a, ∑ g ∈ Inc dst a, if dst e = some (src g) then x e * x g else 0

/-- The local block expression. -/
def beta (a : B) : ℝ :=
  553/58 + SO2 src x a - 2 * SO src x a - (SO src x a ^ 2 - SO2 src x a)/2
    - SO src x a * SI dst x a / 4 - Rv src dst x a / 64
    - ∑ e ∈ Out src a, Hp (x e) + ∑ e ∈ Inc dst a, Hp (x e)

/-- The quadratic form `(∑ x)² - ∑_{e≠f} zbar x_e x_f`. -/
def Qf : ℝ := ∑ e, x e ^ 2 - ∑ e, ∑ f, kap src dst e f * x e * x f

theorem sum_Out (F : E → ℝ) : ∑ a, ∑ e ∈ Out src a, F e = ∑ e, F e := by
  unfold Out
  exact Finset.sum_fiberwise Finset.univ src F

theorem sum_Inc (F : E → ℝ) :
    ∑ a, ∑ e ∈ Inc dst a, F e = ∑ e, F e - ∑ e ∈ Finset.univ.filter (fun e => dst e = none), F e := by
  have h := Finset.sum_fiberwise Finset.univ dst F
  rw [Fintype.sum_option] at h
  unfold Inc
  linarith

theorem sum_src_pairs :
    ∑ e, ∑ f, (if src e = src f then x e * x f else 0) = ∑ a, SO src x a ^ 2 := by
  have h : ∀ e, ∑ f, (if src e = src f then x e * x f else 0) = x e * SO src x (src e) := by
    intro e
    unfold SO Out
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro f _
    by_cases h : src e = src f
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [h]
  rw [← sum_Out src (fun e => x e * SO src x (src e))]
  apply Finset.sum_congr rfl; intro a _
  have : ∀ e ∈ Out src a, x e * SO src x (src e) = x e * SO src x a := by
    intro e he; rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
  unfold SO; ring

theorem sum_req_pairs :
    ∑ e, ∑ f, (if dst f = some (src e) then x e * x f else 0) = ∑ a, SO src x a * SI dst x a := by
  have h : ∀ e, ∑ f, (if dst f = some (src e) then x e * x f else 0) = x e * SI dst x (src e) := by
    intro e
    unfold SI Inc
    rw [Finset.mul_sum, Finset.sum_filter]
  simp_rw [h]
  rw [← sum_Out src (fun e => x e * SI dst x (src e))]
  apply Finset.sum_congr rfl; intro a _
  have : ∀ e ∈ Out src a, x e * SI dst x (src e) = x e * SI dst x a := by
    intro e he; rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
  unfold SO; ring

theorem sum_rev_pairs :
    ∑ e, ∑ f, (if dst f = some (src e) ∧ dst e = some (src f) then x e * x f else 0) =
      ∑ a, Rv src dst x a := by
  have h : ∀ e, ∑ f, (if dst f = some (src e) ∧ dst e = some (src f) then x e * x f else 0) =
      ∑ g ∈ Inc dst (src e), (if dst e = some (src g) then x e * x g else 0) := by
    intro e
    unfold Inc
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro f _
    by_cases h1 : dst f = some (src e) <;> simp [h1]
  simp_rw [h]
  rw [← sum_Out src (fun e => ∑ g ∈ Inc dst (src e), (if dst e = some (src g) then x e * x g else 0))]
  apply Finset.sum_congr rfl; intro a _
  unfold Rv
  apply Finset.sum_congr rfl; intro e he
  rw [(Finset.mem_filter.mp he).2]

theorem sum_kap (hloop : ∀ e, dst e ≠ some (src e)) :
    ∑ e, ∑ f, kap src dst e f * x e * x f =
      (∑ a, SO src x a ^ 2 - ∑ e, x e ^ 2)/2 + (∑ a, SO src x a * SI dst x a)/4 +
        (∑ a, Rv src dst x a)/64 := by
  have hsplit : ∀ e f, kap src dst e f * x e * x f =
      (1/2) * ((if src e = src f then x e * x f else 0) - (if e = f then x e ^ 2 else 0)) +
      (1/8) * (if dst f = some (src e) then x e * x f else 0) +
      (1/8) * (if dst e = some (src f) then x e * x f else 0) +
      (1/64) * (if dst f = some (src e) ∧ dst e = some (src f) then x e * x f else 0) := by
    intro e f
    unfold kap
    by_cases hef : e = f
    · subst hef; simp [hloop e]; ring
    · have h3 := hloop e
      have h4 := hloop f
      by_cases hs : src e = src f
      · have h1 : ¬ dst f = some (src e) := by rw [hs]; exact hloop f
        have h2 : ¬ dst e = some (src f) := by rw [← hs]; exact hloop e
        simp [hef, hs, h1, h2, h3, h4]; ring
      · by_cases h1 : dst f = some (src e) <;>
          by_cases h2 : dst e = some (src f) <;> simp [hef, hs, h1, h2] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hdiag : ∑ e, ∑ f, (if e = f then x e ^ 2 else 0) = ∑ e, x e ^ 2 := by
    apply Finset.sum_congr rfl; intro e _; simp
  have hswap : ∑ e, ∑ f, (if dst e = some (src f) then x e * x f else 0) =
      ∑ e, ∑ f, (if dst f = some (src e) then x e * x f else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro f _
    split_ifs <;> ring
  rw [hdiag, hswap, sum_src_pairs, sum_req_pairs, sum_rev_pairs]
  ring

/-- The block decomposition: `D₀ s + Q(x) - 2∑x = ∑_a β_a + ∑_{private e} Hp(x_e)`. -/
theorem sum_beta (hloop : ∀ e, dst e ≠ some (src e)) :
    ∑ a, beta src dst x a =
      553/58 * (Fintype.card B : ℝ) + Qf src dst x - 2 * ∑ e, x e
        - ∑ e ∈ Finset.univ.filter (fun e => dst e = none), Hp (x e) := by
  have h1 : ∑ a, SO2 src x a = ∑ e, x e ^ 2 := sum_Out src (fun e => x e ^ 2)
  have h2 : ∑ a, SO src x a = ∑ e, x e := sum_Out src x
  have h3 : ∑ a, ∑ e ∈ Out src a, Hp (x e) = ∑ e, Hp (x e) := sum_Out src (fun e => Hp (x e))
  have h4 := sum_Inc dst (fun e => Hp (x e))
  have key : ∀ a, beta src dst x a = 553/58 + (3/2) * SO2 src x a - 2 * SO src x a
      - (1/2) * SO src x a ^ 2 - (1/4) * (SO src x a * SI dst x a) - (1/64) * Rv src dst x a
      - ∑ e ∈ Out src a, Hp (x e) + ∑ e ∈ Inc dst a, Hp (x e) := by
    intro a; unfold beta; ring
  rw [Finset.sum_congr rfl (fun a _ => key a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [h1, h2, h3, h4]
  unfold Qf
  rw [sum_kap src dst x hloop]
  ring

end Sums

end PoissonReserve.Paper1.Gamma2
