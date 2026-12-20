module

public import PoissonReserve.Paper1.BridgeRayOrig
public import PoissonReserve.Paper1.BridgeAssembly

/-!
# P6: one size of the bridge from an accepted ray certificate

`sizeOk` checks, for one size `s`, the warm certificate (`rowsOk`), the original profile
(`kLoop (kfO s)`), and for every degree `j = k + 2` a bank `dR[k]` with
`((1 - bankLoss dR j)^j)⁻¹ ≤ P / S` for the profile's entry `P` (`bankOk`, exact naturals:
`bankLoss d j = (591 d + 2530 (j-1) + 1760) / (1584 d³)`).

`ray_rescue`, `ray_redirection`: an accepted size gives the bridge obligations at every bank
`d ≥ dR[j-2]`: the gate cost is at most `((1 - bankLoss d j)^j)⁻¹ ≤ ((1 - bankLoss dR j)^j)⁻¹`.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.RayCert
open Round PoissonReserve.Paper1 R019 R018 R020

/-- `1584 d³ bankLoss d j`. -/
def bankNum (d j : ℕ) : ℕ := 591 * d + 2530 * (j - 1) + 1760

def bankOk (d j P : ℕ) : Bool :=
  decide (bankNum d j < 1584 * d ^ 3) &&
    decide ((1584 * d ^ 3) ^ j * SC ≤ P * (1584 * d ^ 3 - bankNum d j) ^ j)

theorem bankLoss_eq (d j : ℕ) (hd : 0 < d) (hj : 1 ≤ j) :
    bankLoss d j = (bankNum d j : ℝ) / (1584 * (d : ℝ) ^ 3) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold bankLoss bankNum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj]
  push_cast
  field_simp
  ring

theorem up_bank (d j P : ℕ) (hd : 0 < d) (hj : 1 ≤ j) (h : bankOk d j P = true) :
    0 < 1 - bankLoss d j ∧ Up SC (((1 - bankLoss d j) ^ j)⁻¹) P := by
  simp only [bankOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hD : (0 : ℝ) < 1584 * (d : ℝ) ^ 3 := by positivity
  have hm : (0 : ℝ) < ((1584 * d ^ 3 - bankNum d j : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt h1
  have e : 1 - bankLoss d j = ((1584 * d ^ 3 - bankNum d j : ℕ) : ℝ) / (1584 * (d : ℝ) ^ 3) := by
    rw [bankLoss_eq d j hd hj, Nat.cast_sub h1.le]
    push_cast
    field_simp
  rw [e]
  refine ⟨div_pos hm hD, ?_⟩
  unfold Up
  have hS : (0 : ℝ) < SC := by unfold SC; positivity
  rw [div_pow, inv_div, div_le_div_iff₀ (pow_pos hm j) hS]
  have : (((1584 * d ^ 3) ^ j * SC : ℕ) : ℝ) ≤ ((P * (1584 * d ^ 3 - bankNum d j) ^ j : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast at this ⊢
  linarith

theorem bankLoss_anti (d d' : ℕ) (j : ℕ) (hd : 0 < d) (hdd : d ≤ d') (hj : 1 ≤ j) :
    bankLoss d' j ≤ bankLoss d j := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (d : ℝ) ≤ d' := by exact_mod_cast hdd
  have hc : (0 : ℝ) ≤ 115 / 72 * ((j : ℝ) - 1) + 10 / 9 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  unfold bankLoss
  have a1 : (197 / 528 : ℝ) / (d' : ℝ) ^ 2 ≤ 197 / 528 / (d : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ h0.le h1 2)
  have a2 : (115 / 72 * ((j : ℝ) - 1) + 10 / 9) / (d' : ℝ) ^ 3 ≤
      (115 / 72 * ((j : ℝ) - 1) + 10 / 9) / (d : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_left₀ h0.le h1 3)
  linarith

theorem degreeProfile_gam_nonneg (s j : ℕ) (hs : 0 < s) (hj : j ≤ 2 * s) :
    0 ≤ degreeProfile ((1147 / 12500 : ℝ) / s) j := by
  rw [← gam_eq s hs]
  unfold degreeProfile
  refine Finset.prod_nonneg fun a ha => ?_
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have ha := Finset.mem_range.1 ha
  have hlt : a * 1147 < 12500 * s := by omega
  have e : (a : ℝ) * gam s = (a * 1147 : ℕ) / ((12500 * s : ℕ) : ℝ) := by
    unfold gam GN GD; push_cast; ring
  have : (a : ℝ) * gam s ≤ 1 := by
    rw [e, div_le_one (by positivity)]; exact_mod_cast hlt.le
  linarith

/-- Supports with fewer than `j` edges need no capacities. -/
theorem auxiliary_of_capacities_small {E B R : Type*} [Fintype E] [Fintype B] [Fintype R]
    [DecidableEq E] [DecidableEq B] [DecidableEq R] (net : PhysicalIncidence E B R) (u : ℝ)
    (h0 : 0 ≤ u) (j : ℕ) (hj : 1 ≤ j) (U : ℝ) (hU : 0 ≤ U)
    (h : ∀ (S : Finset E) (hS : compatibleSet (physicalCompatible net) S), j ≤ S.card →
      ∃ (q : Finset S → ℝ) (K : ℕ → ℝ),
        Majorant (redirectionInclusion (restrictIncidence net S hS) u) q ∧
        (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧
        (∀ A : Finset S, A.card + 2 ≤ j → Capacity q A (K A.card)) ∧ uniformProduct K j 0 ≤ U) :
    AuxiliaryBound net u j U := by
  intro S hS b hb
  by_cases hc : j ≤ S.card
  · obtain ⟨q, K, hq, hK, hcap, hUK⟩ := h S hS hc
    have h1 := uniform_contraction q hq.pos hq.empty j hj K hK hcap b hb
    have hs : (∑ e, b e * q {e}) = (3 + u) / 18 * ∑ e, b e := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by
        rw [hq.single, redirectionInclusion_singleton]; ring
    rw [hs] at h1
    have hb0 : 0 ≤ ∑ e, b e := Finset.sum_nonneg fun e _ => hb e
    exact (mul_le_mul_of_nonneg_left (arrayCoefficient_mono _ q hq.le b hb j)
      (Nat.cast_nonneg _)).trans (h1.trans (mul_le_mul_of_nonneg_left hUK (by positivity)))
  · have hz : arrayCoefficient (redirectionInclusion (restrictIncidence net S hS) u) b j = 0 := by
      unfold arrayCoefficient
      refine Finset.sum_eq_zero fun A _ => ?_
      have : A.card ≤ S.card := by
        have := Finset.card_le_univ A
        simpa using this
      rw [if_neg (by omega)]
    rw [hz, mul_zero]
    have hb0 : 0 ≤ ∑ e, b e := Finset.sum_nonneg fun e _ => hb e
    positivity

/-- The size check. -/
def sizeOk (lines : List (ℕ × PriceR ℤ)) (s : ℕ) (cert : List (List (List ℕ)))
    (pwW pwO dR : List ℕ) : Bool :=
  decide (pwW.length = 2 * s - 1) && decide (pwO.length = 2 * s - 1) &&
    decide (dR.length = 2 * s - 1) &&
    (List.range (2 * s - 1)).all (fun k =>
      decide (13 ≤ dR.getD k 0) && decide (2 * (k + 2) ≤ dR.getD k 0 + 1) &&
        ((pwW.getD k 0 != 0 && bankOk (dR.getD k 0) (k + 2) (pwW.getD k 0)) ||
          (pwO.getD k 0 != 0 && bankOk (dR.getD k 0) (k + 2) (pwO.getD k 0)))) &&
    rowsOk lines pwW s 0 cert && kLoop (kfO s) s (2 * s) pwO 0 SC SC

/-- **One size, one degree, one auxiliary time.** -/
theorem ray_aux (lines : List (ℕ × PriceR ℤ)) (hl : ∀ L ∈ lines, L ∈ Prices.linesOne)
    (s : ℕ) (hs : 0 < s) (cert : List (List (List ℕ))) (pwW pwO dR : List ℕ)
    (hok : sizeOk lines s cert pwW pwO dR = true) (j : ℕ) (hj2 : 2 ≤ j) (hjs : j ≤ 2 * s)
    {E B R : Type*} [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
    [DecidableEq R] (net : PhysicalIncidence E B R) (hB : Fintype.card B = s)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    13 ≤ dR.getD (j - 2) 0 ∧ 2 * j ≤ dR.getD (j - 2) 0 + 1 ∧
      0 < 1 - bankLoss (dR.getD (j - 2) 0) j ∧
      AuxiliaryBound net u j ((1 - bankLoss (dR.getD (j - 2) 0) j) ^ j *
        degreeProfile ((1147 / 12500 : ℝ) / s) j) := by
  simp only [sizeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨hW, hO⟩, hD⟩, hall⟩, hrows⟩, horig⟩ := hok
  obtain ⟨⟨h13, hphys⟩, hprof⟩ := hall (j - 2) (by omega)
  rw [show j - 2 + 2 = j by omega] at hphys hprof
  set dd := dR.getD (j - 2) 0 with hdd
  set x : ℝ := (1 - bankLoss dd j)⁻¹ with hx
  have hpos : 0 < 1 - bankLoss dd j := by
    rcases hprof with ⟨-, hb⟩ | ⟨-, hb⟩ <;> exact (up_bank dd j _ (by omega) (by omega) hb).1
  have hxj : x ^ j = ((1 - bankLoss dd j) ^ j)⁻¹ := by rw [hx, inv_pow]
  have hx0 : 0 ≤ x := (inv_pos.2 hpos).le
  have hpj : 0 < (1 - bankLoss dd j) ^ j := pow_pos hpos j
  have hD := degreeProfile_gam_nonneg s j hs hjs
  refine ⟨h13, hphys, hpos, ?_⟩
  -- from `x^j Π ≤ C` to `Π ≤ (1 - A)^j C`
  have hconv : ∀ P : ℝ, x ^ j * P ≤ degreeProfile ((1147 / 12500 : ℝ) / s) j →
      P ≤ (1 - bankLoss dd j) ^ j * degreeProfile ((1147 / 12500 : ℝ) / s) j := by
    intro P hP
    rw [hxj, inv_mul_le_iff₀ hpj] at hP
    exact hP
  apply auxiliary_of_capacities_small net u hu0 j (by omega) _ (mul_nonneg hpj.le hD)
  intro S hS hjS
  have hE : j ≤ Fintype.card S := by simpa using hjS
  rcases hprof with ⟨hne, hb⟩ | ⟨hne, hb⟩
  · obtain ⟨K, hK, hcap, hres⟩ := warm_reserve lines hl pwW s hs cert hrows (by omega) j hj2 hjs
      hne x hx0 (by rw [hxj]; exact (up_bank dd j _ (by omega) (by omega) hb).2)
      (restrictIncidence net S hS) hB hE u hu0 hu1
    exact ⟨_, K, selective_majorant (o := false) _ u hu0 hu1, hK, hcap, hconv _ hres⟩
  · obtain ⟨hk, hres⟩ := reserve_of_kLoop (kfO s) s (2 * s) pwO horig hs j hj2 hjs hjs
      (by omega) hne x hx0 (by rw [hxj]; exact (up_bank dd j _ (by omega) (by omega) hb).2)
    refine ⟨_, _, selective_majorant (o := true) _ u hu0 hu1, ?_, ?_, hconv _ hres⟩
    · intro a ha
      obtain ⟨k1, k2⟩ := hk a ha
      have : (0 : ℝ) < (kfO s a).2 := by exact_mod_cast k1
      rw [le_div_iff₀ this, one_mul]; exact_mod_cast k2
    · intro A hA
      exact orig_capacity (restrictIncidence net S hS) s hB u hu0 hu1 A (hk A.card hA)

/-- **The gate cost at banks above the ray.** -/
theorem ray_cost (s : ℕ) (hs : 0 < s) (j : ℕ) (hj2 : 2 ≤ j) (hjs : j ≤ 2 * s) (dd d : ℕ)
    (h13 : 13 ≤ dd) (hphys : 2 * j ≤ dd + 1) (hpos : 0 < 1 - bankLoss dd j) (hdd : dd ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gateAwareCost d j t * ((1 - bankLoss dd j) ^ j * degreeProfile ((1147 / 12500 : ℝ) / s) j) ≤
      degreeProfile ((1147 / 12500 : ℝ) / s) j := by
  have hD := degreeProfile_gam_nonneg s j hs hjs
  have hd13 : (13 : ℝ) ≤ d := by exact_mod_cast (h13.trans hdd)
  have hph : 2 * (j : ℝ) ≤ d + 1 := by exact_mod_cast (show 2 * j ≤ d + 1 by omega)
  have hg := gateAwareCost_bound d j t hd13 hj2 hph ht0 ht1
  have hl := bankLoss_anti dd d j (by omega) hdd (by omega)
  have hb := (bankLoss_bounds (d : ℝ) j hd13 hj2 hph)
  have h1 : 0 < 1 - bankLoss d j := by linarith [hb.2]
  have hmono : (1 - bankLoss dd j) ^ j ≤ (1 - bankLoss d j) ^ j :=
    pow_le_pow_left₀ hpos.le (by linarith) j
  have hpj : 0 < (1 - bankLoss d j) ^ j := pow_pos h1 j
  calc gateAwareCost d j t * ((1 - bankLoss dd j) ^ j * degreeProfile ((1147 / 12500 : ℝ) / s) j)
      ≤ ((1 - bankLoss d j) ^ j)⁻¹ * ((1 - bankLoss d j) ^ j *
          degreeProfile ((1147 / 12500 : ℝ) / s) j) :=
        mul_le_mul hg (mul_le_mul_of_nonneg_right hmono hD) (mul_nonneg (pow_pos hpos j).le hD)
          (inv_nonneg.2 hpj.le)
    _ = degreeProfile ((1147 / 12500 : ℝ) / s) j := by
        rw [← mul_assoc, inv_mul_cancel₀ hpj.ne', one_mul]

end PoissonReserve.Paper1.RayCert
