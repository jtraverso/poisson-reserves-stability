module

public import PoissonReserve.RescueGateMoments
public import PoissonReserve.RedirectionFactorization


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

def gateVarianceCap (a c : ℝ) : ℝ := 3*(a^2+c^2)/16
def gateInflation (m a c : ℝ) : ℝ := Real.sqrt (1 + gateVarianceCap a c / m^2)

theorem gateVarianceCap_nonneg (a c : ℝ) : 0 ≤ gateVarianceCap a c := by
  unfold gateVarianceCap
  positivity

theorem gateInflation_nonneg (m a c : ℝ) : 0 ≤ gateInflation m a c := Real.sqrt_nonneg _

theorem gateInflation_sq (m a c : ℝ) :
    gateInflation m a c ^ 2 = 1 + gateVarianceCap a c / m^2 := by
  apply Real.sq_sqrt
  exact add_nonneg (by norm_num) (div_nonneg (gateVarianceCap_nonneg a c) (sq_nonneg m))

variable {E B : Type*}

theorem rescueGateMean_lower (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r m : ℝ) (hprivate : m ≤ q+3*a/4+q*r)
    (homit : m ≤ q+3*a/4+q) (hused : m ≤ q+3*a/4+c/4) (e : E) :
    m ≤ rescueGateMean net u q a c r e := by
  unfold rescueGateMean
  split
  · exact hprivate
  · split_ifs
    · exact homit
    · exact hused

variable [Fintype B] [DecidableEq B]

theorem rescueGateFactor_second_bound (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r m : ℝ) (hm : 0 < m) (e : E)
    (hlower : m ≤ rescueGateMean net u q a c r e) :
    gateExpectation (fun z => rescueGateFactor net u q a c r e z ^ 2) ≤
      (gateInflation m a c * rescueGateMean net u q a c r e) ^ 2 := by
  have hv : rescueGateVariance net u a c e ≤ gateVarianceCap a c :=
    rescueGateVariance_bound net u a c e
  have hcap := gateVarianceCap_nonneg a c
  have hs : m^2 ≤ rescueGateMean net u q a c r e ^ 2 := by nlinarith
  have hdiv : 0 ≤ gateVarianceCap a c / m^2 := div_nonneg hcap (sq_nonneg m)
  have hterm := mul_le_mul_of_nonneg_left hs hdiv
  have hcancel : gateVarianceCap a c / m^2 * m^2 = gateVarianceCap a c := by
    field_simp
  rw [hcancel] at hterm
  rw [rescueGateFactor_second_moment, mul_pow, gateInflation_sq]
  nlinarith

theorem rescueGateFactor_l2_bound (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r m : ℝ) (hm : 0 < m) (e : E)
    (hlower : m ≤ rescueGateMean net u q a c r e) :
    Real.sqrt (gateExpectation (fun z => rescueGateFactor net u q a c r e z ^ 2)) ≤
      gateInflation m a c * rescueGateMean net u q a c r e := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (gateInflation_nonneg m a c) (by linarith), ?_⟩
  exact rescueGateFactor_second_bound net u q a c r m hm e hlower

omit [Fintype B] [DecidableEq B] in
theorem rescueGateMean_row_bound (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a c r α t : ℝ) (hα : α = q+3*a/4+c/4) (ht : α*t = q-c/4)
    (hprivate : q*r ≤ q/3+c/6) (e : E) :
    rescueGateMean net u q a c r e ≤ α * rowMultiplier net u t e := by
  cases he : net.requester e with
  | none =>
      simp only [rescueGateMean, rowMultiplier, rowRate, omittedAt, he,
        ite_true, mul_one]
      nlinarith
  | some b =>
      by_cases ho : omittedRow (u b) = net.slot b e
      · simp only [rescueGateMean, rowMultiplier, rowRate, omittedAt, he, ho,
          ite_true, decide_true, mul_one]
        nlinarith
      · simpa [rescueGateMean, rowMultiplier, rowRate, omittedAt, he, ho] using le_of_eq hα.symm

variable [Fintype E] [DecidableEq E]

/-- Concrete elimination of the Bernoulli gates, with a configurable positive baseline.
All three baseline hypotheses are scalar bounds for the explicitly computed row means. -/
theorem rescue_gate_row_comparison (net : RedirectionIncidence E B) (u : B → InjectionState)
    (hu : realizesSupport net u) (q a c r m α t : ℝ)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r) (hm : 0 < m)
    (hmprivate : m ≤ q+3*a/4+q*r) (hmomit : m ≤ q+3*a/4+q)
    (hmused : m ≤ q+3*a/4+c/4)
    (hα : α = q+3*a/4+c/4) (ht : α*t = q-c/4)
    (hprivate : q*r ≤ q/3+c/6) :
    gateExpectation (fun z => ∏ e, rescueGateFactor net u q a c r e z) ≤
      (gateInflation m a c * α) ^ Fintype.card E * ∏ e, rowMultiplier net u t e := by
  have hmean e := rescueGateMean_lower net u q a c r m hmprivate hmomit hmused e
  have hmean0 e : 0 ≤ rescueGateMean net u q a c r e := by linarith [hmean e]
  have hroot e := rescueGateFactor_l2_bound net u q a c r m hm e (hmean e)
  have hrow e := rescueGateMean_row_bound net u q a c r α t hα ht hprivate e
  calc
    _ ≤ ∏ e, Real.sqrt (gateExpectation (fun z => rescueGateFactor net u q a c r e z ^ 2)) :=
      rescue_gate_finner net u hu q a c r hq ha hc hr
    _ ≤ ∏ e, gateInflation m a c * rescueGateMean net u q a c r e := by
      exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun e _ => hroot e)
    _ ≤ ∏ e, gateInflation m a c * (α * rowMultiplier net u t e) := by
      apply Finset.prod_le_prod₀
      · exact fun e _ => mul_nonneg (gateInflation_nonneg m a c) (hmean0 e)
      · exact fun e _ => mul_le_mul_of_nonneg_left (hrow e) (gateInflation_nonneg m a c)
    _ = _ := by
      simp only [← mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow]

/-- The explicit average of separated rescue row factors over the six injections per block. -/
def rescueGateAverage (net : RedirectionIncidence E B) (q a c r : ℝ) : ℝ := by
  classical
  exact ∑ u : B → InjectionState, injectionProductWeight u *
    (if realizesSupport net u then (1/2 : ℝ)^Fintype.card E *
      gateExpectation (fun z => ∏ e, rescueGateFactor net u q a c r e z) else 0)

/-- Averaging the injection realizations recovers the concrete redirection inclusion. -/
theorem rescue_gate_injection_comparison (net : RedirectionIncidence E B)
    (q a c r m α t : ℝ)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r) (hm : 0 < m)
    (hmprivate : m ≤ q+3*a/4+q*r) (hmomit : m ≤ q+3*a/4+q)
    (hmused : m ≤ q+3*a/4+c/4)
    (hα : α = q+3*a/4+c/4) (ht : α*t = q-c/4)
    (hprivate : q*r ≤ q/3+c/6) :
    rescueGateAverage net q a c r ≤
      (gateInflation m a c * α)^Fintype.card E * redirectionInclusion net t Finset.univ := by
  classical
  rw [redirectionInclusion_disintegrate]
  simp_rw [conditional_redirection_inclusion]
  rw [Finset.mul_sum]
  unfold rescueGateAverage
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : realizesSupport net u
  · have hreal : ∀ e ∈ (Finset.univ : Finset E), sourceRealizes net u e := by
      intro e _
      exact hu e
    rw [ite_eq_left hu, ite_eq_left hreal]
    have h := rescue_gate_row_comparison net u hu q a c r m α t hq ha hc hr hm
      hmprivate hmomit hmused hα ht hprivate
    have hw : 0 ≤ injectionProductWeight u * (1/2 : ℝ)^Fintype.card E :=
      mul_nonneg (injectionProductWeight_probability.1 u) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h hw
    simpa only [Finset.card_univ, mul_assoc, mul_left_comm, mul_comm] using hmul
  · have hreal : ¬ ∀ e ∈ (Finset.univ : Finset E), sourceRealizes net u e := by
      intro h
      exact hu (fun e => h e (Finset.mem_univ e))
    rw [ite_eq_right hu, ite_eq_right hreal]
    simp

theorem rescue_gate_coarse_comparison (net : RedirectionIncidence E B)
    (q a c r : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hg : 0 < q+3*a/4) (hprivate : q*r ≤ q/3+c/6) :
    let α := q+3*a/4+c/4
    let t := (q-c/4)/α
    rescueGateAverage net q a c r ≤
      (gateInflation (q+3*a/4) a c * α)^Fintype.card E *
        redirectionInclusion net t Finset.univ := by
  dsimp only
  have hα : 0 < q+3*a/4+c/4 := by linarith
  apply rescue_gate_injection_comparison net q a c r (q+3*a/4) _ _ hq ha hc hr hg
  · nlinarith [mul_nonneg hq hr]
  · linarith
  · linarith
  · rfl
  · calc
      _ = (q-c/4) * ((q+3*a/4+c/4) / (q+3*a/4+c/4)) := by ring
      _ = _ := by rw [div_self (ne_of_gt hα), mul_one]
  · exact hprivate

theorem rescue_gate_refined_comparison (net : RedirectionIncidence E B)
    (q a c r : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hα : 0 < q+3*a/4+c/4) (hqc : c/4 ≤ q) (hqr : c/4 ≤ q*r)
    (hprivate : q*r ≤ q/3+c/6) :
    let α := q+3*a/4+c/4
    let t := (q-c/4)/α
    rescueGateAverage net q a c r ≤
      (gateInflation α a c * α)^Fintype.card E *
        redirectionInclusion net t Finset.univ := by
  dsimp only
  apply rescue_gate_injection_comparison net q a c r (q+3*a/4+c/4) _ _ hq ha hc hr hα
  · linarith
  · linarith
  · exact le_rfl
  · rfl
  · calc
      _ = (q-c/4) * ((q+3*a/4+c/4) / (q+3*a/4+c/4)) := by ring
      _ = _ := by rw [div_self (ne_of_gt hα), mul_one]
  · exact hprivate

end PoissonReserve.R019
