module

public import PoissonReserve.Paper1.BridgeFiniteRow
public import PoissonReserve.DegreeTwoPhysical

/-!
# P6: the bridge for one block (`s = 1`)

With one block the only degree is `j = 2`, and the exact one-block factor `3/4`
(`redirection_one_block_degree_two`) is an auxiliary bound at every time.  It remains to see
`K_2^* (√V m/p)² · 3/4 ≤ 1 - g` with `g = 1147/12500`:

* `d ≥ 13`: the bank charge gives `gateAwareCost ≤ (1 - A'_d)^{-2}` with `A'_d ≤ 1/100`;
* `d = 5, 7, 9, 11`: one piece `[0, 1]` of the interval bound (`costOk`).
-/

@[expose] public section


noncomputable section
open scoped BigOperators
namespace PoissonReserve.Paper1.RayCert
open Round PoissonReserve.Paper1 R019 R018 R020

variable {E B R : Type*} [Fintype E] [Fintype B] [Fintype R] [DecidableEq E] [DecidableEq B]
  [DecidableEq R]

theorem one_block_aux (net : PhysicalIncidence E B R) (hB : Fintype.card B = 1) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : AuxiliaryBound net u 2 (3 / 4) := by
  intro S hS b hb
  have h := redirection_one_block_degree_two (restrictIncidence net S hS) u hu0 hu1 hB b
  have e : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [e]
  linarith

theorem degreeProfile_one_two : degreeProfile ((1147 / 12500 : ℝ) / (1 : ℕ)) 2 = 11353 / 12500 := by
  simp [degreeProfile, Finset.prod_range_succ]; norm_num

def oneP : ℕ := 1210986666666666666666666

theorem one_cost (d : ℕ) (hd : 5 ≤ d) (hodd : d % 2 = 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gateAwareCost d 2 t * (3 / 4) ≤ degreeProfile ((1147 / 12500 : ℝ) / (1 : ℕ)) 2 := by
  rw [degreeProfile_one_two]
  by_cases h13 : 13 ≤ d
  · have hdR : (13 : ℝ) ≤ d := by exact_mod_cast h13
    have hph : 2 * ((2 : ℕ) : ℝ) ≤ d + 1 := by push_cast; linarith
    have hg := gateAwareCost_bound d 2 t hdR le_rfl hph ht0 ht1
    have hb := bankLoss_bounds (d : ℝ) 2 hdR le_rfl hph
    have h1 : (99 / 100 : ℝ) ^ 2 ≤ (1 - bankLoss d 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [hb.2]) 2
    have h2 : ((1 - bankLoss d 2) ^ 2)⁻¹ ≤ ((99 / 100 : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    have : gateAwareCost d 2 t ≤ ((99 / 100 : ℝ) ^ 2)⁻¹ := hg.trans h2
    nlinarith
  · have hc : ∀ P : ℕ, costOk SC d 2 0 1 P = true → (P : ℝ) / SC * (3 / 4) ≤ 11353 / 12500 →
        gateAwareCost d 2 t * (3 / 4) ≤ 11353 / 12500 := by
      intro P hok hP
      have := cost_le_of_costOk SC d 2 (by unfold SC; positivity) hd le_rfl (by omega) 0 1 P hok t
        (by norm_num) (by simpa using ht0) (by simpa using ht1)
      nlinarith
    have hP : (oneP : ℝ) / SC * (3 / 4) ≤ 11353 / 12500 := by unfold oneP SC; norm_num
    refine hc oneP ?_ hP
    have : d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **The bridge for one block**, rescue and redirection. -/
theorem one_block_bridge (net : PhysicalIncidence E B R) (hB : Fintype.card B = 1) (d j : ℕ)
    (hd : 5 ≤ d) (hodd : d % 2 = 1) (hj2 : 2 ≤ j) (hjs : j ≤ 2 * Fintype.card B) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ U : ℝ, AuxiliaryBound net (rescueRefinedTime d j t) j U ∧
      gateAwareCost d j t * U ≤ degreeProfile ((1147 / 12500 : ℝ) / Fintype.card B) j) ∧
    (∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∃ U : ℝ, 0 ≤ U ∧ AuxiliaryBound net (h * repairEta d j) j U ∧
      gateAwareCost d j 0 * U ≤ degreeProfile ((1147 / 12500 : ℝ) / Fintype.card B) j) := by
  have hj : j = 2 := by rw [hB] at hjs; omega
  subst hj
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  rw [hB]
  refine ⟨fun t ht0 ht1 => ?_, fun h h0 h1 => ?_⟩
  · obtain ⟨⟨hu0, hu1⟩, -, hη⟩ := auxiliary_times d 2 t hdR (by norm_num) ht0 ht1
    exact ⟨3 / 4, one_block_aux net hB _ hu0 (hu1.trans hη), one_cost d hd hodd t ht0 ht1⟩
  · obtain ⟨-, ⟨hu0, hu1⟩, hη⟩ := auxiliary_times d 2 h hdR (by norm_num) h0 h1
    exact ⟨3 / 4, by norm_num, one_block_aux net hB _ hu0 (hu1.trans hη),
      one_cost d hd hodd 0 le_rfl zero_le_one⟩

end PoissonReserve.Paper1.RayCert
