module

public import PoissonReserve.RescueGateComparison
public import PoissonReserve.RepairTimeBounds


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019

variable {E B : Type*}

def repairRowAmplitude (net : RedirectionIncidence E B) (u : B → InjectionState) (e : E) : ℝ :=
  match net.requester e with
  | none => 1/3
  | some b => if omittedRow (u b)=net.slot b e then 1 else 0

theorem repairRowAmplitude_nonneg (net : RedirectionIncidence E B) (u : B → InjectionState) (e : E) :
    0 ≤ repairRowAmplitude net u e := by
  unfold repairRowAmplitude
  split
  · norm_num
  · split_ifs <;> norm_num

theorem repairRowAmplitude_rowMultiplier (net : RedirectionIncidence E B)
    (u : B → InjectionState) (t : ℝ) (e : E) :
    rowMultiplier net u t e=1+t*repairRowAmplitude net u e := by
  cases he : net.requester e with
  | none => simp [rowMultiplier,rowRate,omittedAt,repairRowAmplitude,he]; ring
  | some b =>
    by_cases ho : omittedRow (u b)=net.slot b e
    · simp [rowMultiplier,rowRate,omittedAt,repairRowAmplitude,he,ho]
    · simp [rowMultiplier,rowRate,omittedAt,repairRowAmplitude,he,ho]

def repairGateFactor (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a h : ℝ) (e : E) (g : B → Bool) : ℝ :=
  q+a*gateBit (g (net.source e))+h*q*repairRowAmplitude net u e

def repairRowGateMean (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a h : ℝ) (e : E) : ℝ :=
  q+3*a/4+h*q*repairRowAmplitude net u e

theorem repairGateFactor_nonneg (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a h : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hh : 0 ≤ h) (e : E) (g : B→Bool) :
    0 ≤ repairGateFactor net u q a h e g := by
  unfold repairGateFactor
  exact add_nonneg (add_nonneg hq (mul_nonneg ha (gateBit_bounds _).1))
    (mul_nonneg (mul_nonneg hh hq) (repairRowAmplitude_nonneg net u e))

variable [Fintype B] [DecidableEq B]

theorem repairGateFactor_reads (net : RedirectionIncidence E B) (u : B → InjectionState)
    (q a h : ℝ) (e : E) :
    ReadTwo.Reads (gateDependencies net u e) (repairGateFactor net u q a h e) := by
  intro x y hxy
  have hs : x (net.source e)=y (net.source e) := hxy _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
  simp only [repairGateFactor,hs]

theorem repairGateFactor_mean (net : RedirectionIncidence E B) (u : B→InjectionState)
    (q a h : ℝ) (e : E) :
    gateExpectation (repairGateFactor net u q a h e)=repairRowGateMean net u q a h e := by
  have hf : repairGateFactor net u q a h e =
      (fun g => (q+h*q*repairRowAmplitude net u e)+a*gateBit (g (net.source e))) := by
    funext g
    unfold repairGateFactor
    ring
  rw [hf,gateExpectation_affine]
  unfold repairRowGateMean
  ring

theorem repairGateFactor_second_moment (net : RedirectionIncidence E B) (u : B→InjectionState)
    (q a h : ℝ) (e : E) :
    gateExpectation (fun g=>repairGateFactor net u q a h e g^2)=
      repairRowGateMean net u q a h e^2+3*a^2/16 := by
  have hf : (fun g => repairGateFactor net u q a h e g^2) =
      (fun g => ((q+h*q*repairRowAmplitude net u e)+a*gateBit (g (net.source e)))^2) := by
    funext g
    unfold repairGateFactor
    ring
  rw [hf,gateExpectation_affine_square]
  unfold repairRowGateMean
  ring

theorem repairGateFactor_l2 (net : RedirectionIncidence E B) (u : B→InjectionState)
    (q a h : ℝ) (hq : 0 ≤ q) (hh : 0 ≤ h) (hG : 0 < q+3*a/4) (e : E) :
    Real.sqrt (gateExpectation (fun g=>repairGateFactor net u q a h e g^2))≤
      gateInflation (q+3*a/4) a 0 * repairRowGateMean net u q a h e := by
  have hm : q+3*a/4≤repairRowGateMean net u q a h e := by
    unfold repairRowGateMean
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hh hq) (repairRowAmplitude_nonneg net u e))
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (gateInflation_nonneg _ _ _) (by linarith), ?_⟩
  have hs : (q+3*a/4)^2≤repairRowGateMean net u q a h e^2 := by nlinarith
  have hc : 0 ≤ gateVarianceCap a 0/(q+3*a/4)^2 :=
    div_nonneg (gateVarianceCap_nonneg _ _) (sq_nonneg _)
  have hh' := mul_le_mul_of_nonneg_left hs hc
  have hcancel : gateVarianceCap a 0/(q+3*a/4)^2*(q+3*a/4)^2=gateVarianceCap a 0 :=
    div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt hG))
  rw [hcancel] at hh'
  rw [repairGateFactor_second_moment,mul_pow,gateInflation_sq]
  unfold gateVarianceCap at hh' ⊢
  nlinarith

omit [Fintype B] [DecidableEq B] in
theorem repairRowGateMean_row (net : RedirectionIncidence E B) (u : B→InjectionState)
    (q a h : ℝ) (hG : q+3*a/4≠0) (e : E) :
    repairRowGateMean net u q a h e=(q+3*a/4)*rowMultiplier net u (h*q/(q+3*a/4)) e := by
  rw [repairRowAmplitude_rowMultiplier]
  unfold repairRowGateMean
  rw [mul_add,mul_one,←mul_assoc,mul_div_cancel₀ _ hG]

variable [Fintype E] [DecidableEq E]

theorem repair_gate_row_comparison (net : RedirectionIncidence E B) (u : B→InjectionState)
    (hu : realizesSupport net u) (q a h : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hG : 0 < q+3*a/4) :
    gateExpectation (fun g=>∏e,repairGateFactor net u q a h e g)≤
      (gateInflation (q+3*a/4) a 0*(q+3*a/4))^Fintype.card E *
        ∏e,rowMultiplier net u (h*q/(q+3*a/4)) e := by
  have hf : gateExpectation (fun g=>∏e,repairGateFactor net u q a h e g)≤
      ∏e,Real.sqrt (gateExpectation (fun g=>repairGateFactor net u q a h e g^2)) := by
    apply ReadTwo.read_two_finner_arbitrary _ _ (gateDependencies net u)
    · exact fun _=>bernoulliGateWeight_nonneg
    · exact fun _=>bernoulliGateWeight_sum
    · exact repairGateFactor_nonneg net u q a h hq ha hh
    · exact repairGateFactor_reads net u q a h
    · exact rescue_gate_read_two net u hu
  apply hf.trans
  calc
    _ ≤ ∏e,gateInflation (q+3*a/4) a 0*repairRowGateMean net u q a h e :=
      Finset.prod_le_prod₀ (fun _ _=>Real.sqrt_nonneg _) (fun e _=>repairGateFactor_l2 net u q a h hq hh hG e)
    _ = _ := by
      simp_rw [repairRowGateMean_row net u q a h (ne_of_gt hG)]
      simp only [← mul_assoc,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,mul_pow]

def repairGateAverage (net : RedirectionIncidence E B) (q a h : ℝ) : ℝ := by
  classical
  exact ∑u:B→InjectionState,injectionProductWeight u *
    (if realizesSupport net u then (1/2:ℝ)^Fintype.card E *
      gateExpectation (fun g=>∏e,repairGateFactor net u q a h e g) else 0)

theorem repair_gate_injection_comparison (net : RedirectionIncidence E B)
    (q a h : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hh : 0 ≤ h) (hG : 0 < q+3*a/4) :
    repairGateAverage net q a h≤
      (gateInflation (q+3*a/4) a 0*(q+3*a/4))^Fintype.card E *
        redirectionInclusion net (h*q/(q+3*a/4)) Finset.univ := by
  classical
  rw [redirectionInclusion_disintegrate]
  simp_rw [conditional_redirection_inclusion]
  rw [Finset.mul_sum]
  unfold repairGateAverage
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : realizesSupport net u
  · have hreal : ∀e∈(Finset.univ:Finset E),sourceRealizes net u e := fun e _=>hu e
    rw [ite_eq_left hu,ite_eq_left hreal]
    have hf := repair_gate_row_comparison net u hu q a h hq ha hh hG
    have hw : 0 ≤ injectionProductWeight u*(1/2:ℝ)^Fintype.card E :=
      mul_nonneg (injectionProductWeight_probability.1 u) (by positivity)
    simpa only [Finset.card_univ,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hf hw
  · have hreal : ¬∀e∈(Finset.univ:Finset E),sourceRealizes net u e := fun h=>hu (fun e=>h e (Finset.mem_univ e))
    rw [ite_eq_right hu,ite_eq_right hreal]
    simp

theorem repair_gate_multiplier (q a : ℝ) (hqa : q+a=1) (hG : 0 < q+3*a/4) :
    gateInflation (q+3*a/4) a 0*(q+3*a/4)=Real.sqrt ((3+q^2)/4) := by
  have hsq : (gateInflation (q+3*a/4) a 0*(q+3*a/4))^2=(3+q^2)/4 := by
    rw [mul_pow,gateInflation_sq]
    rw [add_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt hG))]
    unfold gateVarianceCap
    have ha : a=1-q := by linarith
    rw [ha]
    ring
  have hleft := mul_nonneg (gateInflation_nonneg (q+3*a/4) a 0) hG.le
  have hright := Real.sqrt_nonneg ((3+q^2)/4)
  have hr : Real.sqrt ((3+q^2)/4)^2=(3+q^2)/4 := Real.sq_sqrt (by positivity)
  nlinarith

theorem repair_gate_path (net : RedirectionIncidence E B) (d j h : ℝ)
    (hd : 5≤d) (hj : 2≤j) (hh : 0 ≤ h) :
    repairGateAverage net (repairSurvival d j) (repairHazard d j) h≤
      Real.sqrt (repairSecondGate d j)^Fintype.card E *
        redirectionInclusion net (h*repairEta d j) Finset.univ := by
  have hq := repairSurvival_bounds d j hd hj
  have ha := repairHazard_bounds d j hd hj
  have hqa : repairSurvival d j+repairHazard d j=1 := by unfold repairSurvival; ring
  have hG : 0 < repairSurvival d j+3*repairHazard d j/4 := by linarith
  have hc := repair_gate_injection_comparison net (repairSurvival d j) (repairHazard d j) h
    (by linarith) ha.1.le hh hG
  rw [repair_gate_multiplier _ _ hqa hG] at hc
  have ht : h*repairSurvival d j/(repairSurvival d j+3*repairHazard d j/4)=h*repairEta d j := by
    have hGeq : repairSurvival d j+3*repairHazard d j/4=(3+repairSurvival d j)/4 := by linarith
    rw [hGeq]
    unfold repairEta
    have hden : 3+repairSurvival d j≠0 := by linarith
    field_simp
  simpa only [ht,repairSecondGate] using hc

end PoissonReserve.R019
