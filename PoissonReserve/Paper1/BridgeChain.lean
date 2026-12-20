module

public import PoissonReserve.Paper1.ReaderContract
public import PoissonReserve.Paper1.BridgeRound

/-!
# P6: the bridge reader's product, as ratios against the degree profile

With `r_a = (1 - (a+1)γ)/(1 - aγ)` the degree profile telescopes (`degreeProfile_telescope`):
`C_j(γ) = ∏_{a<j-1} r_a^{j-1-a}`. The capacity product has the same shape, so

`∏_{a<j-1} (1 - 1/K_a)^{j-1-a} ≤ (∏_{a<j-1} ρ_a^{j-1-a}) · C_j(γ)` whenever `1 - 1/K_a ≤ ρ_a r_a`
(`uniformProduct_le_ratio`).

The reader computes `∏ ρ_a^{j-1-a}` for every `j` at once: `step_n = ∏_{a<n} ρ_a` and
`val_{n+1} = val_n · step_{n+1}`, rounded up at scale `S` (`chain`, `chain_up`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1
open Round

/-- `(1 - (a+1)γ)/(1 - aγ)`. -/
def profRatio (γ : ℝ) (a : ℕ) : ℝ := (1 - ((a : ℝ) + 1) * γ) / (1 - a * γ)

theorem degreeProfile_ratio (γ : ℝ) (j : ℕ) (hj : 1 ≤ j) (h : ∀ a < j, 1 - (a : ℝ) * γ ≠ 0) :
    degreeProfile γ j = ∏ a ∈ Finset.range (j - 1), profRatio γ a ^ (j - 1 - a) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [degreeProfile_telescope γ n fun a ha => h a (by omega)]
  simp [profRatio]

theorem uniformProduct_le_ratio (K ρ : ℕ → ℝ) (γ : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hγ : ∀ a < j, 1 - (a : ℝ) * γ ≠ 0)
    (hK : ∀ a < j - 1, 0 ≤ 1 - 1 / K a) (hr : ∀ a < j - 1, 0 ≤ profRatio γ a)
    (hρ : ∀ a < j - 1, 1 - 1 / K a ≤ ρ a * profRatio γ a) :
    uniformProduct K j 0 ≤
      (∏ a ∈ Finset.range (j - 1), ρ a ^ (j - 1 - a)) * degreeProfile γ j := by
  rw [degreeProfile_ratio γ j hj hγ, ← Finset.prod_mul_distrib, uniformProduct,
    Nat.Ico_zero_eq_range]
  refine Finset.prod_le_prod₀ (fun a ha => pow_nonneg (hK a (Finset.mem_range.1 ha)) _)
    fun a ha => ?_
  have ha := Finset.mem_range.1 ha
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hK a ha) (hρ a ha) _

/-- The rounded chain: `(step_n, val_n)` after `n` depths. -/
def chain (S : ℕ) (rh : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (S, S)
  | n + 1 =>
    let st := mulU S (chain S rh n).1 (rh n)
    (st, mulU S (chain S rh n).2 st)

theorem prod_pow_succ (ρ : ℕ → ℝ) (n : ℕ) :
    ∏ a ∈ Finset.range (n + 1), ρ a ^ (n + 1 - a) =
      (∏ a ∈ Finset.range n, ρ a ^ (n - a)) * ∏ a ∈ Finset.range (n + 1), ρ a := by
  have e : ∏ a ∈ Finset.range (n + 1), ρ a ^ (n + 1 - a) =
      ∏ a ∈ Finset.range (n + 1), (ρ a ^ (n - a) * ρ a) :=
    Finset.prod_congr rfl fun a ha => by
      have := Finset.mem_range.1 ha
      rw [show n + 1 - a = (n - a) + 1 by omega, pow_succ]
  rw [e, Finset.prod_mul_distrib, Finset.prod_range_succ (fun a => ρ a ^ (n - a)) n,
    Nat.sub_self, pow_zero, mul_one]

theorem chain_up (S : ℕ) (hS : 0 < S) (rh : ℕ → ℕ) (ρ : ℕ → ℝ) (h0 : ∀ a, 0 ≤ ρ a)
    (hρ : ∀ a, Up S (ρ a) (rh a)) : ∀ n,
    Up S (∏ a ∈ Finset.range n, ρ a) (chain S rh n).1 ∧
      Up S (∏ a ∈ Finset.range n, ρ a ^ (n - a)) (chain S rh n).2
  | 0 => ⟨by simpa [chain] using Up.one hS, by simpa [chain] using Up.one hS⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := chain_up S hS rh ρ h0 hρ n
    have p1 : 0 ≤ ∏ a ∈ Finset.range n, ρ a := Finset.prod_nonneg fun a _ => h0 a
    have p2 : 0 ≤ ∏ a ∈ Finset.range n, ρ a ^ (n - a) :=
      Finset.prod_nonneg fun a _ => pow_nonneg (h0 a) _
    have hs : Up S (∏ a ∈ Finset.range (n + 1), ρ a) (chain S rh (n + 1)).1 := by
      rw [Finset.prod_range_succ]
      exact Up.mul hS p1 (h0 n) h1 (hρ n)
    refine ⟨hs, ?_⟩
    rw [prod_pow_succ]
    exact Up.mul hS p2 (by rw [Finset.prod_range_succ]; exact mul_nonneg p1 (h0 n)) h2 hs

/-- **Reader step.** A rounded chain value and a rounded bank constant below `S` give
`c^j · Π_j(K) ≤ C_j(γ)` for every `c ≤ cb / S`. -/
theorem reserve_of_chain (S : ℕ) (hS : 0 < S) (K ρ : ℕ → ℝ) (rh : ℕ → ℕ) (γ : ℝ) (j : ℕ)
    (hj : 1 ≤ j) (hγ : ∀ a < j, 1 - (a : ℝ) * γ ≠ 0)
    (hK : ∀ a < j - 1, 0 ≤ 1 - 1 / K a) (hr : ∀ a < j - 1, 0 ≤ profRatio γ a)
    (hρ0 : ∀ a, 0 ≤ ρ a) (hρ : ∀ a < j - 1, 1 - 1 / K a ≤ ρ a * profRatio γ a)
    (hup : ∀ a, Up S (ρ a) (rh a)) (x : ℝ) (hx0 : 0 ≤ x) (cb : ℕ) (hx : Up S x cb)
    (hok : mulU S (chain S rh (j - 1)).2 (powU S cb j) ≤ S) :
    x ^ j * uniformProduct K j 0 ≤ degreeProfile γ j := by
  have hU := uniformProduct_le_ratio K ρ γ j hj hγ hK hr hρ
  have hC := (chain_up S hS rh ρ hρ0 hup (j - 1)).2
  have hD : 0 ≤ degreeProfile γ j := by
    rw [degreeProfile_ratio γ j hj hγ]
    exact Finset.prod_nonneg fun a ha => pow_nonneg (hr a (Finset.mem_range.1 ha)) _
  have hP : 0 ≤ ∏ a ∈ Finset.range (j - 1), ρ a ^ (j - 1 - a) :=
    Finset.prod_nonneg fun a _ => pow_nonneg (hρ0 a) _
  have hm := Up.mul hS (pow_nonneg hx0 j) hP (Up.pow hS hx0 hx j) hC
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : x ^ j * ∏ a ∈ Finset.range (j - 1), ρ a ^ (j - 1 - a) ≤ 1 := by
    refine hm.trans ?_
    rw [div_le_one hSr]
    exact_mod_cast (show mulU S (powU S cb j) (chain S rh (j - 1)).2 ≤ S by
      rw [show mulU S (powU S cb j) (chain S rh (j - 1)).2 =
        mulU S (chain S rh (j - 1)).2 (powU S cb j) by unfold mulU; rw [Nat.mul_comm]]
      exact hok)
  calc x ^ j * uniformProduct K j 0
      ≤ x ^ j * ((∏ a ∈ Finset.range (j - 1), ρ a ^ (j - 1 - a)) * degreeProfile γ j) :=
        mul_le_mul_of_nonneg_left hU (pow_nonneg hx0 j)
    _ = (x ^ j * ∏ a ∈ Finset.range (j - 1), ρ a ^ (j - 1 - a)) * degreeProfile γ j := by ring
    _ ≤ 1 * degreeProfile γ j := mul_le_mul_of_nonneg_right h1 hD
    _ = degreeProfile γ j := one_mul _

end PoissonReserve.Paper1
