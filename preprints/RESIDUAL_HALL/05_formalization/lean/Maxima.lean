import Tariff

noncomputable section
namespace ResidualHall.Extension
open Finset PoissonReserve Tariff
set_option maxHeartbeats 2000000

variable {n L : ℕ} {μ v : ℝ} {B : ℕ → ℝ}

def Weighted {Ω : Type} [Fintype Ω] (n : ℕ) (μ : ℝ) (B : ℕ → ℝ)
    (p : Ω → ℝ) (M : Ω → Finset (Fin n)) :=
  probabilityWeights p ∧ (∀ i, marginalMass p M i = μ/n) ∧
  ∀ j, 2 ≤ j → j ≤ n → ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
    (j.factorial:ℝ)*homogeneousMoment p M j w ≤ B j*((∑ i, w i)/n)^j

theorem count_bound {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {M : Ω → Finset (Fin n)}
    (hn : 0 < n) (h : Weighted n μ B p M) :
    Valid n μ B p (fun u => (M u).card) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have unit (j : ℕ) : avg p (fun u => (M u).card) (ff j) =
      (j.factorial:ℝ) * homogeneousMoment p M j (fun _ => 1) := by
    simp only [avg,ff,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
      homogeneousMoment,monomial,prod_const_one,sum_const,card_powersetCard,
      nsmul_eq_mul,mul_one,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨fun w => by simpa using card_le_univ (M w),h.1,?_,?_⟩
  · have e := unit 1
    rw [homogeneousMoment_one] at e
    simp [h.2.1,avg,ff,show (n:ℝ)*(μ/n)=μ by field_simp] at e
    exact e
  intro j hj hj'
  rw [unit]
  simpa [hn'.ne'] using h.2.2 j hj hj' (fun _ => 1) (by intro;norm_num)

def WeightedMax (n L : ℕ) (μ : ℝ) (B : ℕ → ℝ) (v : ℝ) :=
  (∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (M : Ω → Finset (Fin n)), Weighted n μ B p M →
    avg p (fun u => (M u).card) (hit L) ≤ v ∧ avg p (fun u => (M u).card) (excess L) ≤ v) ∧
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (M : Ω → Finset (Fin n)), Weighted n μ B p M ∧
    avg p (fun u => (M u).card) (hit L) = v ∧ avg p (fun u => (M u).card) (excess L) = v

theorem weighted_max (hn : 0 < n) (h : Both n L μ B v) : WeightedMax n L μ B v := by
  obtain ⟨Ω,inst,p,M,hp,hm,hb,a,b⟩ := weighted_attainment h
  exact ⟨fun _ _ _ _ hv => h.1 _ _ _ (count_bound hn hv),Ω,inst,p,M,⟨hp,hm,hb⟩,a,b⟩

theorem theorem42 {a : ℕ} (ha : 10 ≤ a) (lo : (a:ℝ) ≤ μ) (hi : μ < (a:ℝ)+1)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hl : 2*a+3 ≤ L) (hln : L ≤ n) :
    let Q := bound n μ c
    ∃ i, 1 ≤ i ∧ i ≤ L ∧ L+1 ≤ 2*i ∧
      (∀ j, 1 ≤ j → j ≤ L → Q i / ff i L ≤ Q j / ff j L) ∧
      Both n L μ Q (Q i / ff i L) ∧ WeightedMax n L μ Q (Q i / ff i L) := by
  obtain ⟨i,h1,h2,h3,h4,h5⟩ := threshold ha lo hi hc hc' hl hln
  exact ⟨i,h1,h2,h3,h4,h5,weighted_max (by omega) h5⟩

def Safe (n : ℕ) (B : ℕ → ℝ) (b : ℝ) (k : ℕ) :=
  k ≤ n ∧ ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (M : Ω → Finset (Fin n)),
    Weighted n (meanN n) B p M →
    avg p (fun u => (M u).card) (hit (n-k+1)) < b ∧
    avg p (fun u => (M u).card) (excess (n-k+1)) < b

theorem cutoff {k : ℕ} {b : ℝ} (hk : k < n)
    (good : Side n (n-k+1) B b true) (bad : Side n (n-k) B b false) :
    ∀ j, Safe n B b j ↔ j ≤ k := by
  obtain ⟨v,hv,win⟩ := good
  obtain ⟨w,hw,lose⟩ := bad
  change v < b at win
  change b < w at lose
  obtain ⟨Ω,inst,p,M,valid,eq,_⟩ := (weighted_max (by omega) hw).2
  have mono {T : Type} [Fintype T] (q : T → ℝ) (hq : ∀ i, 0 ≤ q i)
      (X : T → ℕ) {a c : ℕ} (h : a ≤ c) :
      avg q X (hit c) ≤ avg q X (hit a) ∧ avg q X (excess c) ≤ avg q X (excess a) := by
    constructor
    · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq i)
      unfold hit
      split_ifs <;> first | omega | norm_num
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (by omega : X i-(c-1) ≤ X i-(a-1))) (hq i)
  intro j
  constructor
  · rintro ⟨hj,h⟩
    by_contra! t
    have a := (h _ _ _ valid).1
    have e := (mono p valid.1.1 (fun u => (M u).card)
      (show n-j+1 ≤ n-k by omega)).1
    exact (not_lt.mpr (eq.symm.le.trans e)) (a.trans lose)
  · intro hj
    refine ⟨by omega,?_⟩
    intro T i q X h
    obtain ⟨a,c⟩ := (weighted_max (by omega) hv).1 _ _ _ h
    obtain ⟨d,e⟩ := mono q h.1.1 (fun u => (X u).card) (show n-k+1 ≤ n-j+1 by omega)
    exact ⟨(d.trans a).trans_lt win,(e.trans c).trans_lt win⟩

theorem corollary63 :
    (∀ j, Safe 48 (capN 48 Private.best) (1/5000) j ↔ j ≤ 25) ∧
    (∀ j, Safe 48 (envelope 1) (1/5000) j ↔ j ≤ 25) ∧
    (∀ j, Safe 96 (capN 96 Private.best) (7/100000000) j ↔ j ≤ 50) ∧
    (∀ j, Safe 96 (envelope 2) (7/100000000) j ↔ j ≤ 50) :=
  ⟨cutoff (by decide) private48.1.1 private48.2.1,
   cutoff (by decide) private48.1.2 private48.2.2,
   cutoff (by decide) private96.1.1 private96.2.1,
   cutoff (by decide) private96.1.2 private96.2.2⟩

end ResidualHall.Extension


noncomputable section
namespace ResidualHall.Extension
open Finset PoissonReserve Tariff
set_option maxHeartbeats 1400000

/-- Recover the degree zero and one inequalities omitted in the optimization. -/
theorem all_caps {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {n : ℕ} {M : Ω → Finset (Fin n)}
    {μ : ℝ} {B : ℕ → ℝ} (e₀ : B 0 = 1) (e₁ : B 1 = μ) :
    Weighted n μ B p M ↔ probabilityWeights p ∧ (∀ i, marginalMass p M i = μ/n) ∧
      ∀ j, j ≤ n → ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
        (j.factorial:ℝ)*homogeneousMoment p M j w ≤ B j*((∑ i, w i)/n)^j := by
  refine ⟨fun h => ⟨h.1,h.2.1,?_⟩,fun h => ⟨h.1,h.2.1,fun j _ => h.2.2 j⟩⟩
  intro j hj w hw
  match j with
  | 0 => simp [e₀,homogeneousMoment_zero p M h.1]
  | 1 =>
    rw [homogeneousMoment_one,e₁]
    simp only [h.2.1,← mul_sum,Nat.factorial_one,Nat.cast_one,one_mul,pow_one]
    exact le_of_eq (by ring)
  | j+2 => exact h.2.2 _ (by omega) hj w hw

theorem cap_endpoints (n : ℕ) (μ c : ℝ) :
    bound n μ c 0 = 1 ∧ bound n μ c 1 = μ := by
  simp [bound,degreeProfile_one,degreeProfile_zero]

theorem envelope_endpoints (m : ℕ) :
    envelope (m+1) 0 = 1 ∧ envelope (m+1) 1 = meanN (48*(m+1)) := by
  have h0 := Private.A_step m 0 (by omega)
  rw [(Private.endpoint m).1,Private.empty_coeff] at h0
  have h : Private.A (m+1) 1 = Private.size m*Private.mu := by
    unfold Private.size
    simpa using h0
  simp [envelope,Private.empty_coeff,h,meanN,Private.size,Private.mu]
  ring

end ResidualHall.Extension
