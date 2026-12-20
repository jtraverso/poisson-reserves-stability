module

public import PoissonReserve.Paper1.BridgeRayNet
public import PoissonReserve.Paper1.BridgeRowCapacity
public import PoissonReserve.Paper1.BridgePrices.Root08

/-!
# P6: the original-tensor ray profile and small supports

* `reserve_of_kLoop`: any accepted depth loop gives `x^j Π_j(K) ≤ C_j(g/s)` for `K_a = p_a/q_a`.
* `orig_reserve`: the original tensor (`o = true`) with R025's sharp cap `d* s - (9/10) |A|`
  (row `OR025`) and the root `D0` (row `OD0`) at `A = ∅`.
* `auxiliary_small`: a support with fewer than `j` edges has a zero `j`-th coefficient.
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.RayCert
open Round PoissonReserve.Paper1 R019 R018 R020

theorem reserve_of_kLoop (kf : ℕ → ℕ × ℕ) (s r : ℕ) (pw : List ℕ)
    (hloop : kLoop kf s r pw 0 SC SC = true) (hs : 0 < s) (j : ℕ) (hj2 : 2 ≤ j)
    (hjs : j ≤ 2 * s) (hjr : j ≤ r) (hlen : j - 1 ≤ pw.length) (hpw : pw.getD (j - 2) 0 ≠ 0)
    (x : ℝ) (hx0 : 0 ≤ x) (hx : Up SC (x ^ j) (pw.getD (j - 2) 0)) :
    (∀ a, a + 2 ≤ j → 0 < (kf a).2 ∧ (kf a).2 ≤ (kf a).1) ∧
      x ^ j * uniformProduct (fun a => ((kf a).1 : ℝ) / (kf a).2) j 0 ≤
        degreeProfile ((1147 / 12500 : ℝ) / s) j := by
  set rh : ℕ → ℕ := fun a => rhoN s a (kf a).1 (kf a).2 with hrh
  have hsound := kLoop_sound kf s r rh (fun n => rfl) pw 0 hloop
  have hk : ∀ a, a + 2 ≤ j → 0 < (kf a).2 ∧ (kf a).2 ≤ (kf a).1 ∧ GN * (a + 1) < GD * s := by
    intro a ha
    obtain ⟨k1, k2, k3, -⟩ := hsound a (Nat.zero_le _) (by omega) (by omega)
    exact ⟨k1, k2, k3⟩
  refine ⟨fun a ha => ⟨(hk a ha).1, (hk a ha).2.1⟩, ?_⟩
  set K : ℕ → ℝ := fun a => ((kf a).1 : ℝ) / (kf a).2 with hK
  have hK1 : ∀ a, a + 2 ≤ j → 1 ≤ K a := by
    intro a ha
    obtain ⟨k1, k2, -⟩ := hk a ha
    have : (0 : ℝ) < (kf a).2 := by exact_mod_cast k1
    simp only [hK]
    rw [le_div_iff₀ this, one_mul]; exact_mod_cast k2
  rw [← gam_eq s hs]
  set ρ : ℕ → ℝ := fun a => if a + 2 ≤ j then rhoR s a (kf a).1 (kf a).2 else 0 with hρ
  have hspec : ∀ a, a + 2 ≤ j → 0 ≤ rhoR s a (kf a).1 (kf a).2 ∧
      1 - 1 / K a = rhoR s a (kf a).1 (kf a).2 * profRatio (gam s) a ∧
      Up SC (rhoR s a (kf a).1 (kf a).2) (rh a) := by
    intro a ha
    obtain ⟨k1, k2, k3⟩ := hk a ha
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
    exact (profRatio_pos s a hs (hk a (by omega)).2.2).le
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

/-! ## The original profile -/

def oA : ℕ := 46476049083750000
def oB : ℕ := 3470769000000000
def oD : ℕ := 62100000
def rA : ℕ := 80265185000000
def rD : ℕ := 2900000

/-- Capacity of the original profile at depth `a`: R025's cap, or the `D0` root at `a = 0`. -/
def kfO (s a : ℕ) : ℕ × ℕ :=
  if a = 0 ∧ rA * s * oD ^ 2 < oA * s * rD ^ 2 then (rA * s, rD ^ 2) else (oA * s - oB * a, oD ^ 2)

theorem pricesOR025_eq : BridgePrices.pricesOR025 = [⟨oA, -oB, 597743550000000, 0, 0, 0, 0, 0, 0⟩] := rfl
theorem pricesOD0_eq : BridgePrices.pricesOD0 = [⟨rA, 841000000000000, 420500000000000, 0, 0, 0, 0, 0, 0⟩] := rfl
theorem rowOR025_D : BridgePrices.rowOR025.D = oD := rfl
theorem rowOD0_D : BridgePrices.rowOD0.D = rD := rfl

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem orig_capacity (net : RedirectionIncidence E B) (s : ℕ) (hB : Fintype.card B = s)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (A : Finset E)
    (hk : 0 < (kfO s A.card).2 ∧ (kfO s A.card).2 ≤ (kfO s A.card).1) :
    Capacity (topologyArray net (blockMu true net) h) A
      (((kfO s A.card).1 : ℝ) / (kfO s A.card).2) := by
  have hx : timeX h ≤ ((1 / 4 : ℚ) : ℝ) := by
    have := (timeX_bounds h h0 h1).2; push_cast; linarith
  have hK : (0 : ℝ) < ((kfO s A.card).1 : ℝ) / (kfO s A.card).2 := by
    have h2 : (0 : ℝ) < (kfO s A.card).2 := by exact_mod_cast hk.1
    have h3 : (0 : ℝ) < (kfO s A.card).1 := by exact_mod_cast lt_of_lt_of_le hk.1 hk.2
    positivity
  by_cases hr : A.card = 0 ∧ rA * s * oD ^ 2 < oA * s * rD ^ 2
  · have hA : A = ∅ := Finset.card_eq_zero.1 hr.1
    have e : kfO s A.card = (rA * s, rD ^ 2) := if_pos hr
    subst hA
    refine root_capacity_of_row net h h0 h1 (1 / 4) hx le_rfl BridgePrices.rowOD0 _ _ _ _
      BridgePrices.table08_ok BridgePrices.rowOD0_ok _ (by rw [pricesOD0_eq]; exact List.mem_singleton_self _)
      rfl rfl rfl rfl _ (by simpa using hK) ?_
    rw [Finset.card_empty] at e ⊢
    rw [e, rowOD0_D, hB]
    push_cast
    unfold rA rD; push_cast
    rw [div_mul_eq_mul_div]
  · have e : kfO s A.card = (oA * s - oB * A.card, oD ^ 2) := if_neg hr
    rw [e] at hk ⊢
    have hsub : oB * A.card ≤ oA * s := by
      have := hk.2; have h0 : 0 < oD ^ 2 := hk.1; omega
    refine capacity_of_plain_row net h h0 h1 (1 / 4) hx le_rfl BridgePrices.rowOR025 _ _ _ _
      BridgePrices.table08_ok BridgePrices.rowOR025_ok _
      (by rw [pricesOR025_eq]; exact List.mem_singleton_self _) rfl rfl rfl rfl A _
      (by rw [e] at hK; exact hK) ?_
    rw [rowOR025_D, hB, Nat.cast_sub hsub]
    push_cast
    have : (0 : ℝ) < (oD : ℝ) ^ 2 := by unfold oD; positivity
    field_simp
    ring_nf
    exact le_rfl

end PoissonReserve.Paper1.RayCert
