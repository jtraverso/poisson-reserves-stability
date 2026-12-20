module

public import PoissonReserve.Paper1.GateBankFormula
public import PoissonReserve.Paper1.TopologyExcess
public import PoissonReserve.RescueParameterBounds

/-!
# P6: the gate-aware cost on a time interval

On `lo ≤ t ≤ hi` every factor of `gateAwareCost d j t` is monotone in `t`:

* the bank factor `K_j^*` increases with the trigger `c = t/d` (the gate polynomial is
  coefficientwise increasing in `θ` and `α`, and the bank sequence has nonnegative differences);
* the gate mean `α(t)` and the path marginal increase, the row mean increases.

So `gateAwareCost d j t ≤ K_j^*(hi/d) (√V⁺ · m(hi)/p(lo))^j` with
`V⁺ = 1 + 3(a² + hi² c²)/(16 α(lo)²)` (`gateAwareCost_piece`).  The right side is evaluated
in `ℚ` (`gbfQ` is `K_j^*` through the difference recursion of the gate polynomial), and
`costOk` checks it against `P / S` (`cost_le_of_costOk`).  The auxiliary time decreases in `t`
(`rescueRefinedTime_le_lo`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
open Polynomial
namespace PoissonReserve.Paper1
open R019 R016

/-! ## Monotonicity of the bank factor -/

theorem gateTheta_mono {q c c' : ℝ} (hq : 0 < q) (hc : 0 ≤ c) (hcc : c ≤ c') :
    gateTheta q c ≤ gateTheta q c' := by
  unfold gateTheta
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hcc hq.le]

theorem gateAlpha_mono {θ θ' : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ θ') (h1 : θ' ≤ 1) :
    gateAlpha θ ≤ gateAlpha θ' := by
  unfold gateAlpha
  have : (1 - θ') ^ 2 ≤ (1 - θ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem gateBankFactor_mono {d q c c' : ℝ} (j : ℕ) (hd : 0 < d) (hphys : 2 * (j : ℝ) ≤ d + 1)
    (hq : 0 < q) (hc : 0 ≤ c) (hcc : c ≤ c') :
    gateBankFactor d q c j ≤ gateBankFactor d q c' j := by
  have ht := gateTheta_bounds hq hc
  have ht' := gateTheta_bounds hq (hc.trans hcc)
  have hθ := gateTheta_mono hq hc hcc
  have hα := gateAlpha_mono ht.1 hθ ht'.2.le
  unfold gateBankFactor
  exact diffEvalTrunc_mono j _ (rescueBankRho_diffs_nonneg d j hd hphys)
    (gatePoly_mono (gateAlpha_bounds _).1 hα ht.1 hθ j)

/-! ## The cost on an interval -/

theorem gateAwareCost_piece (d : ℝ) (j : ℕ) (hd : 5 ≤ d) (hj : 2 ≤ j)
    (hphys : 2 * (j : ℝ) ≤ d + 1) {lo hi t : ℝ} (hlo : 0 ≤ lo) (hlt : lo ≤ t) (hth : t ≤ hi) :
    gateAwareCost d j t ≤ gateBankFactor d (repairSurvival d j) (hi / d) j *
      (Real.sqrt (1 + 3 * (repairHazard d j ^ 2 + hi ^ 2 * rescueRefinedTrigger d j ^ 2) /
          (16 * rescueRefinedAlpha d j lo ^ 2)) *
        (rescueRowMean d j (rescueRefinedTrigger d j) hi / rescuePathMarginal d lo)) ^ j := by
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd0 : 0 < d := by linarith
  have ha := repairHazard_bounds d j hd hJ
  have hq := repairSurvival_bounds d j hd hJ
  have hc := rescueRefinedTrigger_bounds d j hd hJ
  have hc0 : 0 < rescueRefinedTrigger d j := lt_of_lt_of_le (by positivity) hc.1
  set a := repairHazard d j
  set c := rescueRefinedTrigger d j
  have hg : 0 < repairGateMean d j := by unfold repairGateMean; linarith
  have hαlo : 0 < rescueRefinedAlpha d j lo := by unfold rescueRefinedAlpha; positivity
  have hαt : rescueRefinedAlpha d j lo ≤ rescueRefinedAlpha d j t := by
    unfold rescueRefinedAlpha; nlinarith
  have ht0 : 0 ≤ t := hlo.trans hlt
  -- variance
  have hV : rescueRefinedVariance d j t ≤
      1 + 3 * (a ^ 2 + hi ^ 2 * c ^ 2) / (16 * rescueRefinedAlpha d j lo ^ 2) := by
    unfold rescueRefinedVariance
    have hnum : 3 * (a ^ 2 + t ^ 2 * c ^ 2) ≤ 3 * (a ^ 2 + hi ^ 2 * c ^ 2) := by
      have : t ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ ht0 hth 2
      nlinarith [sq_nonneg c]
    have hden : 16 * rescueRefinedAlpha d j lo ^ 2 ≤ 16 * rescueRefinedAlpha d j t ^ 2 := by
      have := pow_le_pow_left₀ hαlo.le hαt 2
      linarith
    have := div_le_div₀ (by positivity) hnum (by positivity) hden
    linarith
  have hV0 : 0 ≤ rescueRefinedVariance d j t := by unfold rescueRefinedVariance; positivity
  -- row mean and marginal
  have hm0 : 0 ≤ rescueRowMean d j c t := by unfold rescueRowMean; nlinarith
  have hm : rescueRowMean d j c t ≤ rescueRowMean d j c hi := by
    unfold rescueRowMean; nlinarith
  have hp0 : 0 < rescuePathMarginal d lo := rescuePathMarginal_pos d lo hd hlo
  have hp : rescuePathMarginal d lo ≤ rescuePathMarginal d t := by
    unfold rescuePathMarginal
    have : lo / (36 * d) ≤ t / (36 * d) := div_le_div_of_nonneg_right hlt (by positivity)
    linarith
  have hr := div_le_div₀ (hm0.trans hm) hm hp0 hp
  have hr0 : 0 ≤ rescueRowMean d j c t / rescuePathMarginal d t :=
    div_nonneg hm0 (hp0.trans_le hp).le
  have hs := Real.sqrt_le_sqrt hV
  have hprod := mul_le_mul hs hr hr0 (Real.sqrt_nonneg _)
  have hpow := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hr0) hprod j
  have hq0 : 0 < repairSurvival d j := by linarith
  have hK := gateBankFactor_mono j hd0 hphys hq0 (div_nonneg ht0 hd0.le)
    (div_le_div_of_nonneg_right hth hd0.le)
  have hK0 := gateBankFactor_nonneg d _ (hi / d) j hd0 hq0
    (div_nonneg (ht0.trans hth) hd0.le) hphys
  unfold gateAwareCost
  exact mul_le_mul hK hpow (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr0) j) hK0

/-- The auxiliary time decreases along the rescue clock. -/
theorem rescueRefinedTime_le_lo (d : ℝ) (j : ℕ) (hd : 5 ≤ d) (hj : 2 ≤ j) {lo t : ℝ}
    (hlo : 0 ≤ lo) (hlt : lo ≤ t) :
    rescueRefinedTime d j t ≤ rescueRefinedTime d j lo := by
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hq := repairSurvival_bounds d j hd hJ
  have hc := rescueRefinedTrigger_bounds d j hd hJ
  have hd0 : (0 : ℝ) < d := by linarith
  have hc0 : 0 < rescueRefinedTrigger d j := lt_of_lt_of_le (by positivity) hc.1
  have hg : 0 < repairGateMean d j := by unfold repairGateMean; linarith
  have h1 : 0 < rescueRefinedAlpha d j lo := by unfold rescueRefinedAlpha; positivity
  have h2 : 0 < rescueRefinedAlpha d j t := by
    unfold rescueRefinedAlpha; have : 0 ≤ t := hlo.trans hlt; positivity
  unfold rescueRefinedTime
  rw [div_le_div_iff₀ h2 h1]
  unfold rescueRefinedAlpha repairGateMean
  nlinarith [mul_le_mul_of_nonneg_left hlt hc0.le]

/-! ## The rational mirror -/

/-- `ρ_r = d^r / ∏_{u<r} (d - 2u)`. -/
def rhoQ (d : ℚ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => rhoQ d r * d / (d - 2 * r)

theorem rhoQ_cast (d : ℚ) (r : ℕ) : (rhoQ d r : ℝ) = rescueBankRho d r := by
  induction r with
  | zero => simp [rhoQ, rescueBankRho, bankDenominator]
  | succ r ih =>
    simp only [rhoQ]
    push_cast
    rw [ih]
    simp only [rescueBankRho, bankDenominator, Finset.prod_range_succ, pow_succ, div_eq_mul_inv,
      mul_inv]
    ring

/-- `Δ`-evaluation of `(1 + A X + B X²)^n (1 + a₁ X)^e` at `r`. -/
def gq (ρ : ℕ → ℚ) (A B a1 : ℚ) (e : ℕ) : ℕ → ℕ → ℚ
  | 0, r => if e = 0 then ρ r else ρ r + a1 * (ρ (r + 1) - ρ r)
  | n + 1, r => gq ρ A B a1 e n r + A * (gq ρ A B a1 e n (r + 1) - gq ρ A B a1 e n r) +
      B * (gq ρ A B a1 e n (r + 1 + 1) - 2 * gq ρ A B a1 e n (r + 1) + gq ρ A B a1 e n r)

theorem diffEval_quad (c : ℕ → ℝ) (r : ℕ) (A B : ℝ) (p : ℝ[X]) :
    diffEval c r ((1 + C A * X + C B * X ^ 2) * p) = diffEval c r p +
      A * (diffEval c (r + 1) p - diffEval c r p) +
      B * (diffEval c (r + 1 + 1) p - 2 * diffEval c (r + 1) p + diffEval c r p) := by
  have e : (1 + C A * X + C B * X ^ 2) * p = p + C A * (X * p) + C B * (X * (X * p)) := by ring
  rw [e]
  simp only [diffEval_add, diffEval_C_mul, diffEval_X_mul]
  ring

theorem gq_cast (ρ : ℕ → ℚ) (c : ℕ → ℝ) (hc : ∀ r, (ρ r : ℝ) = c r) (A B a1 : ℚ) (e : ℕ)
    (he : e < 2) : ∀ n r, (gq ρ A B a1 e n r : ℝ) =
      diffEval c r ((1 + C (A : ℝ) * X + C (B : ℝ) * X ^ 2) ^ n * (1 + C (a1 : ℝ) * X) ^ e)
  | 0, r => by
    rw [pow_zero, one_mul]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · simp [gq, diffEval_one, hc]
    · have : (1 + C (a1 : ℝ) * X : ℝ[X]) ^ 1 = 1 + C (a1 : ℝ) * (X * 1) := by ring
      rw [this]
      simp only [diffEval_add, diffEval_C_mul, diffEval_X_mul, diffEval_one]
      simp [gq, hc]
  | n + 1, r => by
    rw [pow_succ', mul_assoc, diffEval_quad, ← gq_cast ρ c hc A B a1 e he n r,
      ← gq_cast ρ c hc A B a1 e he n (r + 1), ← gq_cast ρ c hc A B a1 e he n (r + 1 + 1)]
    simp only [gq]
    push_cast
    ring

/-- `K_j^*` in `ℚ`. -/
def gbfQ (d q c : ℚ) (j : ℕ) : ℚ :=
  gq (rhoQ d) (2 * (1 / (1 + 3 * (1 - c / (q + c)) ^ 2)) * (c / (q + c)))
    ((1 / (1 + 3 * (1 - c / (q + c)) ^ 2)) * (c / (q + c)) ^ 2)
    ((1 / (1 + 3 * (1 - c / (q + c)) ^ 2)) * (c / (q + c))) (j % 2) (j / 2) 0

theorem gbfQ_cast (d q c : ℚ) (j : ℕ) : (gbfQ d q c j : ℝ) = gateBankFactor d q c j := by
  unfold gateBankFactor
  rw [diffEvalTrunc_eq _ _ _ (gatePoly_natDegree_le _ _ _), gbfQ,
    gq_cast (rhoQ d) _ (rhoQ_cast d) _ _ _ _ (Nat.mod_lt _ two_pos)]
  unfold gatePoly gateAlpha gateTheta
  push_cast
  rfl

/-! ## Rational scalars -/

def aQ (d j : ℕ) : ℚ := ((d : ℚ) - 3) / ((d : ℚ) * ((d : ℚ) - 3) + 2 * ((j : ℚ) - 1))
def qQ (d j : ℕ) : ℚ := 1 - aQ d j
def cQ (d j : ℕ) : ℚ := qQ d j / ((d : ℚ) * (1 - 1 / (d : ℚ) - 3 / (8 * (d : ℚ) * ((d : ℚ) - 2))))
def alQ (d j : ℕ) (t : ℚ) : ℚ := (3 + qQ d j) / 4 + t * cQ d j / 4
def uQ (d j : ℕ) (t : ℚ) : ℚ := (qQ d j - t * cQ d j / 4) / alQ d j t
def pmQ (d : ℕ) (t : ℚ) : ℚ :=
  2 / 9 - 7 / (72 * (d : ℚ)) - 1 / (48 * (d : ℚ) * ((d : ℚ) - 2)) + t / (36 * (d : ℚ))
def rmQ (d j : ℕ) (t : ℚ) : ℚ := 2 / 9 - 7 * aQ d j / 72 + t * cQ d j / 36
def vQ (d j : ℕ) (lo hi : ℚ) : ℚ :=
  1 + 3 * (aQ d j ^ 2 + hi ^ 2 * cQ d j ^ 2) / (16 * alQ d j lo ^ 2)

theorem aQ_cast (d j : ℕ) : (aQ d j : ℝ) = repairHazard d j := by
  simp [aQ, repairHazard, rescueTransferA]
theorem qQ_cast (d j : ℕ) : (qQ d j : ℝ) = repairSurvival d j := by
  simp [qQ, repairSurvival, aQ_cast]
theorem cQ_cast (d j : ℕ) : (cQ d j : ℝ) = rescueRefinedTrigger d j := by
  simp [cQ, rescueRefinedTrigger, qQ_cast, R016.gainFactor]
theorem alQ_cast (d j : ℕ) (t : ℚ) : (alQ d j t : ℝ) = rescueRefinedAlpha d j t := by
  simp [alQ, rescueRefinedAlpha, repairGateMean, qQ_cast, cQ_cast]
theorem uQ_cast (d j : ℕ) (t : ℚ) : (uQ d j t : ℝ) = rescueRefinedTime d j t := by
  simp [uQ, rescueRefinedTime, alQ_cast, qQ_cast, cQ_cast]
theorem pmQ_cast (d : ℕ) (t : ℚ) : (pmQ d t : ℝ) = rescuePathMarginal d t := by
  simp [pmQ, rescuePathMarginal, R016.endpointMarginal]
theorem rmQ_cast (d j : ℕ) (t : ℚ) :
    (rmQ d j t : ℝ) = rescueRowMean d j (rescueRefinedTrigger d j) t := by
  simp [rmQ, rescueRowMean, aQ_cast, cQ_cast]
theorem vQ_cast (d j : ℕ) (lo hi : ℚ) : (vQ d j lo hi : ℝ) =
    1 + 3 * (repairHazard d j ^ 2 + hi ^ 2 * rescueRefinedTrigger d j ^ 2) /
      (16 * rescueRefinedAlpha d j lo ^ 2) := by
  simp [vQ, aQ_cast, cQ_cast, alQ_cast]

/-- The rational test of a time piece against the number `P / S`. -/
def costOk (S d j : ℕ) (lo hi : ℚ) (P : ℕ) : Bool :=
  decide (0 ≤ gbfQ d (qQ d j) (hi / d) j) && decide (0 ≤ rmQ d j hi) &&
    decide (gbfQ d (qQ d j) (hi / d) j ^ 2 * (vQ d j lo hi * (rmQ d j hi / pmQ d lo) ^ 2) ^ j ≤
      ((P : ℚ) / S) ^ 2)

theorem cost_le_of_costOk (S d j : ℕ) (hS : 0 < S) (hd : 5 ≤ d) (hj : 2 ≤ j)
    (hphys : 2 * j ≤ d + 1) (lo hi : ℚ) (P : ℕ) (hok : costOk S d j lo hi P = true)
    (t : ℝ) (hlo : 0 ≤ (lo : ℝ)) (hlt : (lo : ℝ) ≤ t) (hth : t ≤ hi) :
    gateAwareCost d j t ≤ (P : ℝ) / S := by
  simp only [costOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h0, hm0⟩, hle⟩ := hok
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hph : 2 * (j : ℝ) ≤ d + 1 := by exact_mod_cast hphys
  have hpiece := gateAwareCost_piece d j hdR hj hph hlo hlt hth
  have hle' : ((gbfQ d (qQ d j) (hi / d) j ^ 2 *
      (vQ d j lo hi * (rmQ d j hi / pmQ d lo) ^ 2) ^ j : ℚ) : ℝ) ≤ (((P : ℚ) / S) ^ 2 : ℚ) := by
    exact_mod_cast hle
  push_cast at hle'
  rw [gbfQ_cast, vQ_cast, rmQ_cast, pmQ_cast, qQ_cast] at hle'
  have h0' : (0 : ℝ) ≤ gbfQ d (qQ d j) (hi / d) j := by exact_mod_cast h0
  have hm0' : (0 : ℝ) ≤ rmQ d j hi := by exact_mod_cast hm0
  rw [gbfQ_cast, qQ_cast] at h0'
  rw [rmQ_cast] at hm0'
  push_cast at h0' hle'
  set G := gateBankFactor d (repairSurvival d j) (hi / d) j
  set V := 1 + 3 * (repairHazard d j ^ 2 + hi ^ 2 * rescueRefinedTrigger d j ^ 2) /
      (16 * rescueRefinedAlpha d j lo ^ 2)
  set Rr := rescueRowMean d j (rescueRefinedTrigger d j) hi / rescuePathMarginal d lo
  have hV0 : 0 ≤ V := by
    have : 0 ≤ rescueRefinedAlpha d j lo ^ 2 := sq_nonneg _
    positivity
  have hR0 : 0 ≤ Rr := div_nonneg hm0' (rescuePathMarginal_pos d lo hdR hlo).le
  have hZ0 : 0 ≤ G * (Real.sqrt V * Rr) ^ j := mul_nonneg h0' (by positivity)
  have hsq : (G * (Real.sqrt V * Rr) ^ j) ^ 2 = G ^ 2 * (V * Rr ^ 2) ^ j := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, mul_pow, Real.sq_sqrt hV0]
  have hW0 : (0 : ℝ) ≤ (P : ℝ) / S := by positivity
  have : G * (Real.sqrt V * Rr) ^ j ≤ (P : ℝ) / S := by
    rw [← hsq] at hle'
    nlinarith
  exact hpiece.trans this

end PoissonReserve.Paper1
