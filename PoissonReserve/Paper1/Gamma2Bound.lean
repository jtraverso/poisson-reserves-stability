module

public import PoissonReserve.Paper1.Gamma2Assembly

/-!
# γ₂(V) = 58/(553 s): the abstract quadratic bound

`zbar_quadratic_bound`: on every incidence structure with `s` blocks (at most two outgoing edges
and at most three incidences per block, no loops) and every nonnegative load,
`∑_{e ≠ f} zbar(e,f) x_e x_f ≤ (1 - (58/553)/s) (∑ x)²`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.Gamma2

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

section Bound
variable (src : E → B) (dst : E → Option B) (x : E → ℝ)

open Classical in
/-- The reverse partner of a block (itself if it has none). -/
def partner (a : B) : B := if h : ∃ b, Rev src dst a b then h.choose else a

theorem partner_rev (a : B) (h : ∃ b, Rev src dst a b) : Rev src dst a (partner src dst a) := by
  unfold partner; rw [dif_pos h]; exact h.choose_spec

theorem partner_partner (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3)
    (a : B) (h : ∃ b, Rev src dst a b) : partner src dst (partner src dst a) = a := by
  have h1 := partner_rev src dst a h
  have h2 : ∃ b, Rev src dst (partner src dst a) b := ⟨a, rev_symm src dst h1⟩
  exact rev_unique src dst hinc (partner_rev src dst _ h2) (rev_symm src dst h1)

theorem sum_beta_nonneg (hx : ∀ e, 0 ≤ x e) (hout : ∀ a, (Out src a).card ≤ 2)
    (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3) : 0 ≤ ∑ a, beta src dst x a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => ∃ b, Rev src dst a b)]
  have hU : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ ∃ b, Rev src dst a b), beta src dst x a := by
    apply Finset.sum_nonneg; intro a ha
    exact beta_unpaired src dst x hx hout hinc a (fun b hb => (Finset.mem_filter.mp ha).2 ⟨b, hb⟩)
  have hswap : ∑ a ∈ Finset.univ.filter (fun a => ∃ b, Rev src dst a b), beta src dst x (partner src dst a) =
      ∑ a ∈ Finset.univ.filter (fun a => ∃ b, Rev src dst a b), beta src dst x a := by
    apply Finset.sum_nbij' (partner src dst) (partner src dst)
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rev_symm src dst (partner_rev src dst a h)⟩⟩
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rev_symm src dst (partner_rev src dst a h)⟩⟩
    · intro a ha; exact partner_partner src dst hinc a (Finset.mem_filter.mp ha).2
    · intro a ha; exact partner_partner src dst hinc a (Finset.mem_filter.mp ha).2
    · intro a _; rfl
  have hP : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a => ∃ b, Rev src dst a b),
      (beta src dst x a + beta src dst x (partner src dst a)) := by
    apply Finset.sum_nonneg; intro a ha
    exact beta_pair src dst x hx hinc (partner_rev src dst a (Finset.mem_filter.mp ha).2)
  rw [Finset.sum_add_distrib, hswap] at hP
  linarith

/-- The linearized all-block inequality `D₀ s + Q(x) - 2 ∑ x ≥ 0`. -/
theorem core_ineq (hloop : ∀ e, dst e ≠ some (src e)) (hx : ∀ e, 0 ≤ x e)
    (hout : ∀ a, (Out src a).card ≤ 2) (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3) :
    0 ≤ 553/58 * (Fintype.card B : ℝ) + Qf src dst x - 2 * ∑ e, x e := by
  have h1 := sum_beta src dst x hloop
  have h2 := sum_beta_nonneg src dst x hx hout hinc
  have h3 : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => dst e = none), Hp (x e) :=
    Finset.sum_nonneg (fun e _ => Hp_nonneg _)
  linarith

theorem Qf_smul (t : ℝ) : Qf src dst (fun e => t * x e) = t ^ 2 * Qf src dst x := by
  unfold Qf
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro e _; ring
  · apply Finset.sum_congr rfl; intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f _; ring

/-- Coercivity: `(∑ x)² ≤ D₀ s Q(x)`. -/
theorem Qf_lower (hloop : ∀ e, dst e ≠ some (src e)) (hx : ∀ e, 0 ≤ x e)
    (hout : ∀ a, (Out src a).card ≤ 2) (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3)
    (hs : 0 < Fintype.card B) :
    (∑ e, x e) ^ 2 ≤ 553/58 * (Fintype.card B : ℝ) * Qf src dst x := by
  have hS : 0 ≤ ∑ e, x e := Finset.sum_nonneg (fun e _ => hx e)
  have hs' : (0 : ℝ) < Fintype.card B := by exact_mod_cast hs
  have hD : (0 : ℝ) < 553/58 * (Fintype.card B : ℝ) := by positivity
  rcases hS.eq_or_lt with h | h
  · have hx0 : ∀ e, x e = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hx e)).mp h.symm
      intro e; exact this e (Finset.mem_univ e)
    have hQ : Qf src dst x = 0 := by unfold Qf; simp [hx0]
    rw [← h, hQ]; simp
  · set S := ∑ e, x e with hSdef
    set t := 553/58 * (Fintype.card B : ℝ) / S with htdef
    have ht : 0 ≤ t := by positivity
    have key := core_ineq src dst (fun e => t * x e) hloop (fun e => mul_nonneg ht (hx e)) hout hinc
    rw [Qf_smul, ← Finset.mul_sum] at key
    have htS : t * S = 553/58 * (Fintype.card B : ℝ) := by
      rw [htdef]; exact div_mul_cancel₀ _ (ne_of_gt h)
    have h1 : 553/58 * (Fintype.card B : ℝ) ≤ t ^ 2 * Qf src dst x := by linarith
    have h2 : (553/58 * (Fintype.card B : ℝ)) * S ^ 2 ≤
        (553/58 * (Fintype.card B : ℝ)) ^ 2 * Qf src dst x := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg S)
      rw [show t ^ 2 * Qf src dst x * S ^ 2 = (t * S) ^ 2 * Qf src dst x by ring, htS] at this
      linarith
    nlinarith

/-- **The abstract degree-two bound.** -/
theorem zbar_quadratic_bound (hloop : ∀ e, dst e ≠ some (src e)) (hx : ∀ e, 0 ≤ x e)
    (hout : ∀ a, (Out src a).card ≤ 2) (hinc : ∀ a, (Out src a).card + (Inc dst a).card ≤ 3)
    (hs : 0 < Fintype.card B) :
    ∑ e, ∑ f, (if e = f then 0 else zbar src dst e f * x e * x f) ≤
      (1 - (58/553) / (Fintype.card B : ℝ)) * (∑ e, x e) ^ 2 := by
  have hterm : ∀ e f, (if e = f then 0 else zbar src dst e f * x e * x f) =
      x e * x f + kap src dst e f * x e * x f - (if e = f then x e ^ 2 else 0) := by
    intro e f
    by_cases h : e = f
    · subst h; simp [kap_self src dst hloop e]; ring
    · rw [if_neg h, if_neg h, zbar_eq src dst hloop e f h]; ring
  have hL : ∑ e, ∑ f, (if e = f then 0 else zbar src dst e f * x e * x f) =
      (∑ e, x e) ^ 2 - Qf src dst x := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    unfold Qf
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [hL]
  have hQ := Qf_lower src dst x hloop hx hout hinc hs
  have hs' : (0 : ℝ) < Fintype.card B := by exact_mod_cast hs
  have h1 : (58/553) / (Fintype.card B : ℝ) * (∑ e, x e) ^ 2 ≤ Qf src dst x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs']
    nlinarith
  nlinarith

end Bound

end PoissonReserve.Paper1.Gamma2
