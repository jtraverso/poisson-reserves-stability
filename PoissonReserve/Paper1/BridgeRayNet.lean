module

public import PoissonReserve.Paper1.BridgeRaySound
public import PoissonReserve.Paper1.BridgeRay
public import PoissonReserve.Paper1.AuxiliaryContraction

/-!
# P6: an accepted ray certificate bounds every redirection network

`warm_reserve`: if `rowsOk` accepts the certificate of size `s`, then every redirection network
with `s` blocks and at least `j` edges has capacities from certified lines of `Prices.linesOne`
whose product satisfies `x^j Π_j(K) ≤ C_j(g/s)`, for every `x` with `x^j ≤ pw[j-2] / S`.

`auxiliary_of_capacities_small`: supports with fewer than `j` edges have no `j`-th coefficient,
so they need no capacities.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.RayCert
open Round PoissonReserve.Paper1 R019 R018 R020

theorem reserve_of_chainP (K ρ : ℕ → ℝ) (rh : ℕ → ℕ) (γ : ℝ) (j : ℕ)
    (hj : 1 ≤ j) (hγ : ∀ a < j, 1 - (a : ℝ) * γ ≠ 0)
    (hK : ∀ a < j - 1, 0 ≤ 1 - 1 / K a) (hr : ∀ a < j - 1, 0 ≤ profRatio γ a)
    (hρ0 : ∀ a, 0 ≤ ρ a) (hρ : ∀ a < j - 1, 1 - 1 / K a ≤ ρ a * profRatio γ a)
    (hup : ∀ a, Up SC (ρ a) (rh a)) (x : ℝ) (hx0 : 0 ≤ x) (P : ℕ) (hx : Up SC (x ^ j) P)
    (hok : mulU SC (chain SC rh (j - 1)).2 P ≤ SC) :
    x ^ j * uniformProduct K j 0 ≤ degreeProfile γ j := by
  have hS : 0 < SC := by unfold SC; positivity
  have hU := uniformProduct_le_ratio K ρ γ j hj hγ hK hr hρ
  have hC := (chain_up SC hS rh ρ hρ0 hup (j - 1)).2
  have hD : 0 ≤ degreeProfile γ j := by
    rw [degreeProfile_ratio γ j hj hγ]
    exact Finset.prod_nonneg fun a ha => pow_nonneg (hr a (Finset.mem_range.1 ha)) _
  have hP : 0 ≤ ∏ a ∈ Finset.range (j - 1), ρ a ^ (j - 1 - a) :=
    Finset.prod_nonneg fun a _ => pow_nonneg (hρ0 a) _
  have hm := Up.mul hS (pow_nonneg hx0 j) hP hx hC
  have hSr : (0 : ℝ) < SC := by exact_mod_cast hS
  have h1 : x ^ j * ∏ a ∈ Finset.range (j - 1), ρ a ^ (j - 1 - a) ≤ 1 := by
    refine hm.trans ?_
    rw [div_le_one hSr]
    have : mulU SC P (chain SC rh (j - 1)).2 = mulU SC (chain SC rh (j - 1)).2 P := by
      unfold mulU; rw [Nat.mul_comm]
    exact_mod_cast (this ▸ hok)
  calc x ^ j * uniformProduct K j 0
      ≤ x ^ j * ((∏ a ∈ Finset.range (j - 1), ρ a ^ (j - 1 - a)) * degreeProfile γ j) :=
        mul_le_mul_of_nonneg_left hU (pow_nonneg hx0 j)
    _ = (x ^ j * ∏ a ∈ Finset.range (j - 1), ρ a ^ (j - 1 - a)) * degreeProfile γ j := by ring
    _ ≤ 1 * degreeProfile γ j := mul_le_mul_of_nonneg_right h1 hD
    _ = degreeProfile γ j := one_mul _

theorem getD_mem_or {α : Type*} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; simp
  | some x => left; simpa using List.mem_iff_getElem?.2 ⟨i, h⟩

theorem gam_eq (s : ℕ) (hs : 0 < s) : gam s = (1147 / 12500 : ℝ) / s := by
  have : (0 : ℝ) < s := by exact_mod_cast hs
  unfold gam GN GD; push_cast; field_simp

theorem gam_ne (s j : ℕ) (hs : 0 < s) (hj : j ≤ 2 * s) : ∀ a < j, 1 - (a : ℝ) * gam s ≠ 0 := by
  intro a ha
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have e : (a : ℝ) * gam s = (a * 1147 : ℕ) / ((12500 * s : ℕ) : ℝ) := by
    unfold gam GN GD; push_cast; ring
  have hlt : a * 1147 < 12500 * s := by omega
  have : (a : ℝ) * gam s < 1 := by
    rw [e, div_lt_one (by positivity)]; exact_mod_cast hlt
  linarith

theorem countLine_real (L : ℕ × PriceR ℤ) (hD : 0 < L.1) (s b q r a : ℕ) :
    countLine (L.2.real L.1) s b q r a = (lineNum L s b q r a : ℝ) / (L.1 : ℝ) ^ 2 := by
  have : (0 : ℝ) < (L.1 : ℝ) ^ 2 := by positivity
  unfold countLine PriceR.real lineNum
  push_cast
  field_simp

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

/-- **Warm ray profile.** An accepted certificate gives certified capacities and the reserve
inequality on every network with `s` blocks and at least `j` edges. -/
theorem warm_reserve (lines : List (ℕ × PriceR ℤ)) (hl : ∀ L ∈ lines, L ∈ Prices.linesOne)
    (pw : List ℕ) (s : ℕ) (hs : 0 < s) (cert : List (List (List ℕ)))
    (hc : rowsOk lines pw s 0 cert = true) (hlen : 2 * s - 1 ≤ pw.length)
    (j : ℕ) (hj2 : 2 ≤ j) (hjs : j ≤ 2 * s) (hpw : pw.getD (j - 2) 0 ≠ 0)
    (x : ℝ) (hx0 : 0 ≤ x) (hx : Up SC (x ^ j) (pw.getD (j - 2) 0))
    (net : RedirectionIncidence E B) (hB : Fintype.card B = s) (hE : j ≤ Fintype.card E)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∃ K : ℕ → ℝ, (∀ a, a + 2 ≤ j → 1 ≤ K a) ∧
      (∀ A : Finset E, A.card + 2 ≤ j → Capacity (topologyArray net (blockMu false net) h) A (K A.card)) ∧
      x ^ j * uniformProduct K j 0 ≤ degreeProfile ((1147 / 12500 : ℝ) / s) j := by
  set b := (branchBlocks net).card with hb
  set q := (reciprocalBlocks net).card with hq
  have hr := card_le_rmax net
  rw [hB] at hr
  have h2b : 2 * b ≤ Fintype.card E := by
    refine (two_branch_le_shared net).trans ?_
    exact Finset.card_le_univ _
  have hb4 : 4 * b ≤ 3 * s := by unfold rmax at hr; omega
  have hqs : q ≤ s := by rw [← hB]; exact Finset.card_le_univ _
  obtain ⟨idx, hidx⟩ := rowsOk_sound lines pw s cert 0 hc b q (Nat.zero_le _) hb4 hqs
  set r := rmaxN s b q with hrdef
  have hrr : rmaxN s b q = rmax s b q := rfl
  set Ls := idx.map fun i => lines.getD i dflt with hLs
  set kf : ℕ → ℕ × ℕ := fun a => kMin s b q r a Ls (0, 0) with hkf
  set rh : ℕ → ℕ := fun a => rhoN s a (kf a).1 (kf a).2 with hrh
  have hloop : kLoop kf s r pw 0 (chain SC rh 0).1 (chain SC rh 0).2 = true := hidx
  have hr' : Fintype.card E ≤ rmax s b q := hr
  have hjr : j ≤ r := by rw [hrdef, hrr]; omega
  have hsound := kLoop_sound kf s r rh (fun n => rfl) pw 0 hloop
  -- each read depth carries an admissible certified line
  have hline : ∀ a, a + 2 ≤ j → ∃ L ∈ lines, lineGood L s b q r a = true ∧
      kf a = ((lineNum L s b q r a).toNat, L.1 ^ 2) ∧ 0 < (kf a).2 ∧ (kf a).2 ≤ (kf a).1 ∧
        GN * (a + 1) < GD * s := by
    intro a ha
    obtain ⟨k1, k2, k3, -⟩ := hsound a (Nat.zero_le _) (by omega) (by omega)
    rcases kMin_spec s b q r a Ls (0, 0) with he | ⟨L, hL, hg, he⟩
    · exact absurd (show (kf a).2 = 0 by simp only [hkf]; rw [he]) (by omega)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hL
      rcases getD_mem_or lines i dflt with hm | hd
      · exact ⟨_, hm, hg, he, k1, k2, k3⟩
      · rw [hd] at hg; simp [lineGood, dflt] at hg
  set K : ℕ → ℝ := fun a => ((kf a).1 : ℝ) / (kf a).2 with hK
  have hK1 : ∀ a, a + 2 ≤ j → 1 ≤ K a := by
    intro a ha
    obtain ⟨-, -, -, -, k1, k2, -⟩ := hline a ha
    have : (0 : ℝ) < (kf a).2 := by exact_mod_cast k1
    simp only [hK]
    rw [le_div_iff₀ this, one_mul]; exact_mod_cast k2
  have hKval : ∀ a, a + 2 ≤ j → ∃ L ∈ lines, lineGood L s b q r a = true ∧
      K a = (lineNum L s b q r a : ℝ) / (L.1 : ℝ) ^ 2 := by
    intro a ha
    obtain ⟨L, hL, hg, he, -⟩ := hline a ha
    refine ⟨L, hL, hg, ?_⟩
    simp only [lineGood, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hn : 0 ≤ lineNum L s b q r a := le_trans (by positivity) hg.1.1.1
    have hc : (((lineNum L s b q r a).toNat : ℕ) : ℝ) = ((lineNum L s b q r a : ℤ) : ℝ) := by
      have := Int.toNat_of_nonneg hn
      exact_mod_cast this
    simp only [hK, he]
    rw [hc]
    push_cast
    rfl
  refine ⟨K, hK1, ?_, ?_⟩
  · intro A hA
    obtain ⟨L, hL, hg, he⟩ := hKval A.card hA
    simp only [lineGood, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨hnum, hw⟩, ht⟩, hD⟩ := hg
    have hDr : (0 : ℝ) < (L.1 : ℝ) ^ 2 := by positivity
    refine capacity_of_counts net h h0 h1 L (hl L hL) ?_ ?_ A (K A.card)
      (lt_of_lt_of_le one_pos (hK1 A.card hA)) ?_
    · simp only [PriceR.real]; exact div_nonneg (by exact_mod_cast hw) hDr.le
    · simp only [PriceR.real]; exact div_nonneg (by exact_mod_cast ht) hDr.le
    · rw [hB, ← hrr, countLine_real L hD, he]
  · rw [← gam_eq s hs]
    set ρ : ℕ → ℝ := fun a => if a + 2 ≤ j then rhoR s a (kf a).1 (kf a).2 else 0 with hρ
    have hspec : ∀ a, a + 2 ≤ j → 0 ≤ rhoR s a (kf a).1 (kf a).2 ∧
        1 - 1 / K a = rhoR s a (kf a).1 (kf a).2 * profRatio (gam s) a ∧
        Up SC (rhoR s a (kf a).1 (kf a).2) (rh a) := by
      intro a ha
      obtain ⟨-, -, -, -, k1, k2, k3⟩ := hline a ha
      exact rhoR_spec s a _ _ hs k1 k2 k3
    obtain ⟨-, -, -, k4⟩ := hsound (j - 2) (Nat.zero_le _) (by omega) (by omega)
    rw [Nat.sub_zero] at k4
    have hok : mulU SC (chain SC rh (j - 1)).2 (pw.getD (j - 2) 0) ≤ SC := by
      rcases k4 with k4 | k4
      · exact absurd k4 hpw
      · rwa [show j - 2 + 1 = j - 1 by omega] at k4
    refine reserve_of_chainP K ρ rh (gam s) j (by omega) (gam_ne s j hs hjs) ?_ ?_ ?_ ?_ ?_ x hx0 _
      hx hok
    · intro a ha
      have := hK1 a (by omega)
      rw [sub_nonneg]
      exact div_le_one_of_le₀ this (by linarith)
    · intro a ha
      obtain ⟨-, -, -, -, -, -, k3⟩ := hline a (by omega)
      exact (profRatio_pos s a hs k3).le
    · intro a
      simp only [hρ]
      split_ifs with ha
      · exact (hspec a ha).1
      · exact le_rfl
    · intro a ha
      have ha' : a + 2 ≤ j := by omega
      simp only [hρ, if_pos ha']
      exact (hspec a ha').2.1.le
    · intro a
      simp only [hρ]
      split_ifs with ha
      · exact (hspec a ha).2.2
      · unfold Up; positivity

end PoissonReserve.Paper1.RayCert
