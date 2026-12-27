module

public import PoissonReserveSolution.CompleteLP
public import PoissonReserve.Paper1.TwoBanksTwoLevel
public import PoissonReserve.Paper1.TwoBanksTable

@[expose] public section

/-!
# P9 completed: greedy rule, strict gain, and the uniform column of the table

`reserva-dos-bancos.md`:

* **Greedy rule = exact maximum of the relaxation.** `twoBank_coeff_le_lpValue`: `J_j` is at most
  the exact value of the linear relaxation with factors `D(u,v) = R_d(u) R_d(v)`, caps
  `b(u,v) = ∏_t L_t^{k_t}/k_t! · C_{k_t}(1/s)` (Maclaurin inside each type) and budget
  `Λ^j/j! · C_j(1/s)`.  `twoBank_greedy`: that value is attained by the greedy point, it is the
  maximum of the relaxation and the minimum of the dual certificates; the optimal `ζ` is `0` or
  the factor of a state (the last one used).  The general statement is `LP.lp_exact`.
* **Strict gain.** `twoLevel_strict`: if `α₁, α₂ < 1` then `α₁^j + α₂^j < 1` for `j ≥ 2`, so the
  two-level factor `1 - (j-1)/d (1 - α₁^j - α₂^j)` is `< 1`.  `twoBank_strict_adaptive_reserve`:
  with `h* = min_{2≤j≤s} (j-1)(1-α₁^j-α₂^j)/d / ∑_{a<j} a/(1-aγ₀) > 0`, the reserve `γ₀ + h*`
  holds through rank `s` for every activity with those bank shares.
* **Uniform column.** `s γ₀ = 16/31` for `(16,32)` and `48/95` for `(48,96)`, as reserve and as
  optimum under common positivity of a bank (`twoBank_uniform_16_32`, `twoBank_uniform_48_96`).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace PoissonReserve.Paper1.TwoBanks

open LP

/-! ## The relaxation as an instance of the general LP -/

/-- States `(u, v)` with `u + v ≤ j` (`u`, `v` = columns used in banks 0 and 1). -/
def states (j : ℕ) : Finset (ℕ × ℕ) :=
  (range (j + 1) ×ˢ range (j + 1)).filter fun p => p.1 + p.2 ≤ j

theorem sum_states (j : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ u ∈ range (j + 1), ∑ v ∈ range (j + 1 - u), F u v = ∑ p ∈ states j, F p.1 p.2 := by
  rw [states, sum_filter, sum_product]
  refine sum_congr rfl fun u hu => ?_
  have hu' := mem_range.mp hu
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [mem_range, mem_filter]
  omega

theorem mem_states {j : ℕ} {p : ℕ × ℕ} (hp : p ∈ states j) : p.1 + p.2 ≤ j :=
  (mem_filter.mp hp).2

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- Bank factor of a state. -/
def stateFactor (d : ℕ) (p : ℕ × ℕ) : ℝ := bankRatio d p.1 * bankRatio d p.2

/-- Normalized cap of a state: Maclaurin inside each type, collisions between types allowed. -/
def stateCap (pr : R → Option (Fin 2) → ℝ) (a : Edge R C → ℝ) (s j : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∏ t, (typeShare pr a t ^ kvec (j - p.1 - p.2) p.1 p.2 t /
    ((kvec (j - p.1 - p.2) p.1 p.2 t).factorial : ℝ) *
      degreeProfile (1 / s) (kvec (j - p.1 - p.2) p.1 p.2 t))

theorem degreeProfile_inv_nonneg {s k : ℕ} (hk : k ≤ s) : 0 ≤ degreeProfile (1 / (s : ℝ)) k := by
  unfold degreeProfile
  refine prod_nonneg fun a ha => ?_
  have ha' := mem_range.mp ha
  have hs : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  rw [mul_one_div, sub_nonneg, div_le_one hs]
  exact_mod_cast (by omega : a ≤ s)

theorem kvec_le {j u v : ℕ} (h : u + v ≤ j) (t : Option (Fin 2)) : kvec (j - u - v) u v t ≤ j := by
  rcases t with _ | c
  · simp only [kvec]; omega
  · simp only [kvec]; split_ifs <;> omega

theorem typeShare_nonneg {pr : R → Option (Fin 2) → ℝ} (hp : TypeLaw pr) {a : Edge R C → ℝ}
    (ha : ∀ e, 0 ≤ a e) (t : Option (Fin 2)) : 0 ≤ typeShare pr a t :=
  sum_nonneg fun i _ => mul_nonneg (hp.1 i t) (rowMass_nonneg ha i t)

theorem stateCap_nonneg {pr : R → Option (Fin 2) → ℝ} (hp : TypeLaw pr) {a : Edge R C → ℝ}
    (ha : ∀ e, 0 ≤ a e) {s j : ℕ} (hjs : j ≤ s) (p : ℕ × ℕ) (hp' : p ∈ states j) :
    0 ≤ stateCap pr a s j p := by
  unfold stateCap
  refine prod_nonneg fun t _ => mul_nonneg (div_nonneg (pow_nonneg (typeShare_nonneg hp ha t) _)
    (Nat.cast_nonneg _)) (degreeProfile_inv_nonneg ((kvec_le (mem_states hp') t).trans hjs))

/-- **P9: `J_j` is at most the exact value of the type relaxation.** -/
theorem twoBank_coeff_le_lpValue {pr : R → Option (Fin 2) → ℝ} (hp : TypeLaw pr)
    (hs : 1 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e) (j : ℕ) (hjs : j ≤ Fintype.card R) :
    (generatingPolynomial (weight pr) output a).coeff j ≤
      lpValue (states j) (stateFactor (Fintype.card C)) (stateCap pr a (Fintype.card R) j)
        (lawIntensity (weight pr) output a ^ j / (j.factorial : ℝ) *
          degreeProfile (1 / Fintype.card R) j) := by
  set Λ := lawIntensity (weight pr) output a
  have hΛ : 0 ≤ Λ := lawIntensity_nonneg _ _ (weight_probability hp hsd).1 a ha
  set m : ℕ × ℕ → ℝ := fun q => stateMass pr a j q.1 q.2
  have hcap0 : ∀ q ∈ states j, 0 ≤ stateCap pr a (Fintype.card R) j q :=
    fun q hq => stateCap_nonneg hp ha hjs q hq
  have hC0 : 0 ≤ Λ ^ j / (j.factorial : ℝ) * degreeProfile (1 / Fintype.card R) j :=
    mul_nonneg (div_nonneg (pow_nonneg hΛ j) (Nat.cast_nonneg _)) (degreeProfile_inv_nonneg hjs)
  have hW : elementaryCoefficient univ (rowIntensity pr a) j ≤
      Λ ^ j / (j.factorial : ℝ) * degreeProfile (1 / Fintype.card R) j := by
    have hmac := maclaurin_finset (univ : Finset R) (rowIntensity pr a) j
      (fun i _ => rowIntensity_nonneg hp ha i)
    rwa [card_univ, ← lawIntensity_eq hp hsd, choose_mul_pow_eq _ _ hjs (by omega)] at hmac
  have hfeas : Feasible (states j) (stateCap pr a (Fintype.card R) j)
      (Λ ^ j / (j.factorial : ℝ) * degreeProfile (1 / Fintype.card R) j) m := by
    refine ⟨fun q hq => ⟨stateMass_nonneg hp ha j q.1 q.2, ?_⟩, ?_⟩
    · refine (stateMass_le hp ha j q.1 q.2).trans ?_
      unfold stateCap
      refine prod_le_prod₀ (fun t _ => elementaryCoefficient_nonneg _ _ _
        (fun i _ => mul_nonneg (hp.1 i t) (rowMass_nonneg ha i t))) (fun t _ => ?_)
      exact elementary_type_le hp ha t _ ((kvec_le (mem_states hq) t).trans hjs) (by omega)
    · have := sum_stateMass hp a j
      rw [sum_states j (fun u v => stateMass pr a j u v)] at this
      simp only [m]
      rw [this]
      exact hW
  refine (coeff_le_states hp ha hsd j).trans (le_of_eq_of_le ?_ (le_lpValue _ _ _ _ hcap0 hC0 m hfeas))
  rw [sum_states j (fun u v => bankRatio (Fintype.card C) u * bankRatio (Fintype.card C) v *
    stateMass pr a j u v)]
  rfl

/-- **P9, greedy rule.** The exact value of the relaxation is attained by the greedy point with a
threshold `ζ` that is `0` or the factor of a state; it is the maximum of the relaxation and the
minimum of the dual certificates `ζ C_j(1/s) + ∑ (D - ζ)_+ b`, and it bounds `J_j`. -/
theorem twoBank_greedy {pr : R → Option (Fin 2) → ℝ} (hp : TypeLaw pr)
    (hs : 1 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C)
    (a : Edge R C → ℝ) (ha : ∀ e, 0 ≤ a e) (j : ℕ) (hjs : j ≤ Fintype.card R) :
    ∃ ζ θ : ℝ, 0 ≤ ζ ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      (ζ = 0 ∨ ∃ q ∈ states j, stateFactor (Fintype.card C) q = ζ) ∧
      Feasible (states j) (stateCap pr a (Fintype.card R) j)
        (lawIntensity (weight pr) output a ^ j / (j.factorial : ℝ) *
          degreeProfile (1 / Fintype.card R) j)
        (greedyPoint (stateFactor (Fintype.card C)) (stateCap pr a (Fintype.card R) j) ζ θ) ∧
      ∑ q ∈ states j, stateFactor (Fintype.card C) q *
          greedyPoint (stateFactor (Fintype.card C)) (stateCap pr a (Fintype.card R) j) ζ θ q =
        lpValue (states j) (stateFactor (Fintype.card C)) (stateCap pr a (Fintype.card R) j)
          (lawIntensity (weight pr) output a ^ j / (j.factorial : ℝ) *
            degreeProfile (1 / Fintype.card R) j) ∧
      lpValue (states j) (stateFactor (Fintype.card C)) (stateCap pr a (Fintype.card R) j)
          (lawIntensity (weight pr) output a ^ j / (j.factorial : ℝ) *
            degreeProfile (1 / Fintype.card R) j) =
        dualValue (states j) (stateFactor (Fintype.card C)) (stateCap pr a (Fintype.card R) j)
          (lawIntensity (weight pr) output a ^ j / (j.factorial : ℝ) *
            degreeProfile (1 / Fintype.card R) j) ζ ∧
      (generatingPolynomial (weight pr) output a).coeff j ≤
        dualValue (states j) (stateFactor (Fintype.card C)) (stateCap pr a (Fintype.card R) j)
          (lawIntensity (weight pr) output a ^ j / (j.factorial : ℝ) *
            degreeProfile (1 / Fintype.card R) j) ζ := by
  set Λ := lawIntensity (weight pr) output a
  have hΛ : 0 ≤ Λ := lawIntensity_nonneg _ _ (weight_probability hp hsd).1 a ha
  have hcap0 : ∀ q ∈ states j, 0 ≤ stateCap pr a (Fintype.card R) j q :=
    fun q hq => stateCap_nonneg hp ha hjs q hq
  have hC0 : 0 ≤ Λ ^ j / (j.factorial : ℝ) * degreeProfile (1 / Fintype.card R) j :=
    mul_nonneg (div_nonneg (pow_nonneg hΛ j) (Nat.cast_nonneg _)) (degreeProfile_inv_nonneg hjs)
  obtain ⟨ζ, θ, hζ0, hθ0, hθ1, hcase, hfeas, hval⟩ := lp_greedy _ (stateFactor (Fintype.card C))
    _ _ hcap0 hC0
  have hle := le_lpValue _ (stateFactor (Fintype.card C)) _ _ hcap0 hC0 _ hfeas
  have hge := lpValue_le_dual _ (stateFactor (Fintype.card C)) _ _ hcap0 hC0 ζ hζ0
  have heq : lpValue (states j) (stateFactor (Fintype.card C)) (stateCap pr a (Fintype.card R) j)
      (Λ ^ j / (j.factorial : ℝ) * degreeProfile (1 / Fintype.card R) j) =
      dualValue (states j) (stateFactor (Fintype.card C)) (stateCap pr a (Fintype.card R) j)
      (Λ ^ j / (j.factorial : ℝ) * degreeProfile (1 / Fintype.card R) j) ζ := by linarith
  refine ⟨ζ, θ, hζ0, hθ0, hθ1, hcase, hfeas, by linarith, heq, ?_⟩
  rw [← heq]
  exact twoBank_coeff_le_lpValue hp hs hsd a ha j hjs

/-! ## Strict gain when no bank carries all the activity -/

theorem sq_add_sq_lt_one {α₁ α₂ : ℝ} (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂) (hα : α₁ + α₂ ≤ 1)
    (h1' : α₁ < 1) (h2' : α₂ < 1) : α₁ ^ 2 + α₂ ^ 2 < 1 := by
  rcases h1.eq_or_lt with h | h
  · subst h; nlinarith
  · nlinarith [mul_pos h (by linarith : (0 : ℝ) < 1 - α₁)]

/-- `α₁^j + α₂^j < 1` for `j ≥ 2` when both shares are `< 1`. -/
theorem pow_add_pow_lt_one {α₁ α₂ : ℝ} (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂) (hα : α₁ + α₂ ≤ 1)
    (h1' : α₁ < 1) (h2' : α₂ < 1) {j : ℕ} (hj : 2 ≤ j) : α₁ ^ j + α₂ ^ j < 1 := by
  have e1 : α₁ ^ j ≤ α₁ ^ 2 := pow_le_pow_of_le_one h1 h1'.le hj
  have e2 : α₂ ^ j ≤ α₂ ^ 2 := pow_le_pow_of_le_one h2 h2'.le hj
  linarith [sq_add_sq_lt_one h1 h2 hα h1' h2']

/-- **Strict gain of the two-level bound** in every degree `2 ≤ j ≤ d`. -/
theorem twoLevel_strict {α₁ α₂ : ℝ} (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂) (hα : α₁ + α₂ ≤ 1)
    (h1' : α₁ < 1) (h2' : α₂ < 1) {j d : ℕ} (hj : 2 ≤ j) (hd : 0 < d) :
    1 - ((j : ℝ) - 1) / d * (1 - α₁ ^ j - α₂ ^ j) < 1 := by
  have hq := pow_add_pow_lt_one h1 h2 hα h1' h2' hj
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have : 0 < ((j : ℝ) - 1) / d * (1 - α₁ ^ j - α₂ ^ j) :=
    mul_pos (div_pos hj1 hdR) (by linarith)
  linarith

/-- The degree-`j` gain ratio `(j-1)(1-α₁^j-α₂^j)/d / ∑_{a<j} a/(1-aγ₀)`. -/
def gainRatio (s d : ℕ) (α₁ α₂ : ℝ) (j : ℕ) : ℝ :=
  (((j : ℝ) - 1) * (1 - α₁ ^ j - α₂ ^ j) / d) /
    ∑ a ∈ range j, (a : ℝ) / (1 - a * uniformReserve s d)

/-- `h* = min_{2 ≤ j ≤ s} gainRatio`. -/
def adaptiveGain (s d : ℕ) (α₁ α₂ : ℝ) (hs : 2 ≤ s) : ℝ :=
  (Icc 2 s).inf' (nonempty_Icc.mpr hs) (gainRatio s d α₁ α₂)

theorem rescaledSum_pos {s d j : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) (hj : 2 ≤ j) (hjs : j ≤ s) :
    0 < ∑ a ∈ range j, (a : ℝ) / (1 - a * uniformReserve s d) := by
  have hnn : ∀ a ∈ range j, 0 ≤ (a : ℝ) / (1 - a * uniformReserve s d) := fun a ha =>
    div_nonneg (Nat.cast_nonneg _)
      (uniformReserve_factor_pos hs hsd (by have := mem_range.mp ha; omega)).le
  have h1 : (0 : ℝ) < ((1 : ℕ) : ℝ) / (1 - (1 : ℕ) * uniformReserve s d) := by
    have := uniformReserve_factor_pos hs hsd (a := 1) (by omega)
    positivity
  exact lt_of_lt_of_le h1 (single_le_sum hnn (mem_range.mpr (by omega)))

theorem adaptiveGain_pos {s d : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d) {α₁ α₂ : ℝ} (h1 : 0 ≤ α₁)
    (h2 : 0 ≤ α₂) (hα : α₁ + α₂ ≤ 1) (h1' : α₁ < 1) (h2' : α₂ < 1) :
    0 < adaptiveGain s d α₁ α₂ hs := by
  unfold adaptiveGain
  obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_inf' (nonempty_Icc.mpr hs) (gainRatio s d α₁ α₂)
  rw [hjeq]
  obtain ⟨hj2, hjs⟩ := mem_Icc.mp hj
  unfold gainRatio
  have hq := pow_add_pow_lt_one h1 h2 hα h1' h2' hj2
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  exact div_pos (div_pos (mul_pos hj1 (by linarith)) hdR) (rescaledSum_pos (by omega) hsd hj2 hjs)

/-- **P9, strict adaptive gain.** If `α₁, α₂ < 1`, then `h* > 0` and the reserve `γ₀ + h*`
holds through rank `s` for every activity whose bank shares are `α₁ Λ, α₂ Λ`. -/
theorem twoBank_strict_adaptive_reserve {pr : R → Option (Fin 2) → ℝ} (hp : TypeLaw pr)
    (hs : 2 ≤ Fintype.card R) (hsd : Fintype.card R ≤ Fintype.card C)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα : α₁ + α₂ ≤ 1) (h1' : α₁ < 1) (h2' : α₂ < 1) :
    uniformReserve (Fintype.card R) (Fintype.card C) <
        uniformReserve (Fintype.card R) (Fintype.card C) +
          adaptiveGain (Fintype.card R) (Fintype.card C) α₁ α₂ hs ∧
      ∀ (a : Edge R C → ℝ), (∀ e, 0 ≤ a e) →
        typeShare pr a (some 0) = α₁ * lawIntensity (weight pr) output a →
        typeShare pr a (some 1) = α₂ * lawIntensity (weight pr) output a →
        ∀ j ≤ Fintype.card R, (generatingPolynomial (weight pr) output a).coeff j ≤
          lawIntensity (weight pr) output a ^ j / (j.factorial : ℝ) *
            degreeProfile (uniformReserve (Fintype.card R) (Fintype.card C) +
              adaptiveGain (Fintype.card R) (Fintype.card C) α₁ α₂ hs) j := by
  have hpos := adaptiveGain_pos hs hsd hα₁ hα₂ hα h1' h2'
  refine ⟨by linarith, fun a ha h₁ h₂ => ?_⟩
  refine twoBank_adaptive_reserve hp (by omega) hsd α₁ α₂ hα₁ hα₂ hα _ hpos.le ?_ a ha h₁ h₂
  intro j hj2 hjs
  have hle : adaptiveGain (Fintype.card R) (Fintype.card C) α₁ α₂ hs ≤
      gainRatio (Fintype.card R) (Fintype.card C) α₁ α₂ j :=
    inf'_le _ (mem_Icc.mpr ⟨hj2, hjs⟩)
  have hS := rescaledSum_pos (by omega) hsd hj2 hjs
  unfold gainRatio at hle
  rw [le_div_iff₀ hS] at hle
  exact hle

/-! ## The uniform column of the table -/

theorem uniformReserve_16_32 : (16 : ℝ) * uniformReserve 16 32 = 16 / 31 := by
  unfold uniformReserve; norm_num

theorem uniformReserve_48_96 : (48 : ℝ) * uniformReserve 48 96 = 48 / 95 := by
  unfold uniformReserve; norm_num

/-- **P9 table, `(s,d) = (16,32)`, uniform column.** Reserve `g = 16/31`, optimal when every row
uses a common bank with positive probability. -/
theorem twoBank_uniform_16_32 {pr : R → Option (Fin 2) → ℝ} (hp : TypeLaw pr)
    (hR : Fintype.card R = 16) (hC : Fintype.card C = 32) :
    FactorialReserve (weight pr : Sample R C → ℝ) output ((16 / 31 : ℝ) / 16) 16 ∧
      ∀ (b₀ : Fin 2), (∀ i, 0 < pr i (some b₀)) → ∀ {γ : ℝ} {r : ℕ}, 2 ≤ r →
        FactorialReserve (weight pr : Sample R C → ℝ) output γ r → 16 * γ ≤ 16 / 31 := by
  have hg : uniformReserve 16 32 = (16 / 31 : ℝ) / 16 := by unfold uniformReserve; norm_num
  refine ⟨?_, fun b₀ hpos γ r hr h => ?_⟩
  · have := twoBank_uniform_reserve (R := R) (C := C) hp (by rw [hR]; norm_num) (by rw [hR, hC]; norm_num)
    rwa [hR, hC, hg] at this
  · have := twoBank_uniform_optimal (R := R) (C := C) hp (by rw [hR]; norm_num) (by rw [hR, hC]; norm_num) b₀ hpos hr h
    rw [hR, hC, hg] at this
    linarith

/-- **P9 table, `(s,d) = (48,96)`, uniform column.** Reserve `g = 48/95`, optimal likewise. -/
theorem twoBank_uniform_48_96 {pr : R → Option (Fin 2) → ℝ} (hp : TypeLaw pr)
    (hR : Fintype.card R = 48) (hC : Fintype.card C = 96) :
    FactorialReserve (weight pr : Sample R C → ℝ) output ((48 / 95 : ℝ) / 48) 48 ∧
      ∀ (b₀ : Fin 2), (∀ i, 0 < pr i (some b₀)) → ∀ {γ : ℝ} {r : ℕ}, 2 ≤ r →
        FactorialReserve (weight pr : Sample R C → ℝ) output γ r → 48 * γ ≤ 48 / 95 := by
  have hg : uniformReserve 48 96 = (48 / 95 : ℝ) / 48 := by unfold uniformReserve; norm_num
  refine ⟨?_, fun b₀ hpos γ r hr h => ?_⟩
  · have := twoBank_uniform_reserve (R := R) (C := C) hp (by rw [hR]; norm_num) (by rw [hR, hC]; norm_num)
    rwa [hR, hC, hg] at this
  · have := twoBank_uniform_optimal (R := R) (C := C) hp (by rw [hR]; norm_num) (by rw [hR, hC]; norm_num) b₀ hpos hr h
    rw [hR, hC, hg] at this
    linarith

end PoissonReserve.Paper1.TwoBanks
