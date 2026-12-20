module

public import PoissonReserve.Paper1.BridgeRayAll
public import PoissonReserve.Paper1.BridgeFiniteOne
public import PoissonReserve.Paper1.BridgeFiniteData.F02
public import PoissonReserve.Paper1.BridgeFiniteData.F03
public import PoissonReserve.Paper1.BridgeFiniteData.F04
public import PoissonReserve.Paper1.BridgeFiniteData.F05
public import PoissonReserve.Paper1.BridgeFiniteData.F06
public import PoissonReserve.Paper1.BridgeFiniteData.F07
public import PoissonReserve.Paper1.BridgeFiniteData.F08
public import PoissonReserve.Paper1.BridgeFiniteData.F09
public import PoissonReserve.Paper1.BridgeFiniteData.F10

/-!
# P6: the finite bridge rows

`FiniteBridge` asks the bridge for sizes `s ≤ 10` below the ray (`d < rayDR s j`) and for `s = 1`.
* `s = 1`: `one_block_bridge` (exact factor `3/4`).
* the 89 rows of `finList` (every finite row except `(s, d) = (2, 7)`): `finite_row` with the
  time-split certificates of `BridgeFiniteData`.
* `(s, d) = (2, 7)` is not in `FiniteBridge`: it is `Rescue27`/`Redirection27` (R025).
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1.RayCert
open PoissonReserve.Paper1 R019 R020

def finList : List (ℕ × ℕ × ℕ) :=
  [(2, 2, 9), (2, 2, 11), (2, 2, 13), (2, 3, 9), (2, 3, 11), (2, 3, 13), (2, 4, 9), (2, 4, 11), (3, 2, 11), (3, 2, 13), (3, 2, 15), (3, 3, 11), (3, 3, 13), (3, 3, 15), (3, 3, 17), (3, 4, 11), (3, 4, 13), (3, 4, 15), (3, 5, 11), (3, 6, 11), (4, 2, 13), (4, 2, 15), (4, 2, 17), (4, 3, 13), (4, 3, 15), (4, 3, 17), (4, 3, 19), (4, 4, 13), (4, 4, 15), (4, 4, 17), (4, 4, 19), (4, 5, 13), (4, 5, 15), (4, 5, 17), (4, 6, 13), (5, 2, 17), (5, 2, 19), (5, 3, 17), (5, 3, 19), (5, 3, 21), (5, 4, 17), (5, 4, 19), (5, 4, 21), (5, 4, 23), (5, 5, 17), (5, 5, 19), (5, 5, 21), (5, 5, 23), (5, 6, 17), (5, 6, 19), (6, 2, 21), (6, 3, 21), (6, 3, 23), (6, 4, 21), (6, 4, 23), (6, 4, 25), (6, 5, 21), (6, 5, 23), (6, 5, 25), (6, 6, 21), (6, 6, 23), (6, 7, 21), (7, 3, 25), (7, 4, 25), (7, 4, 27), (7, 4, 29), (7, 5, 25), (7, 5, 27), (7, 5, 29), (7, 6, 25), (7, 6, 27), (7, 7, 25), (8, 3, 27), (8, 4, 27), (8, 4, 29), (8, 5, 27), (8, 5, 29), (8, 6, 27), (8, 6, 29), (8, 7, 27), (8, 7, 29), (9, 4, 31), (9, 5, 31), (9, 5, 33), (9, 6, 31), (9, 6, 33), (9, 7, 31), (10, 6, 35), (10, 7, 35)]

theorem rayDR_small : ∀ s < 11, ∀ j < 21, rayDR s j < 64 := by decide +kernel

def finCond (s j d : ℕ) : Bool :=
  decide (2 ≤ s) && decide (5 ≤ d) && decide (d % 2 = 1) && decide (7 * s ≤ 2 * d + 2) &&
    decide (2 ≤ j) && decide (j ≤ 2 * s) && decide (2 * j ≤ d + 1) && decide (j + 2 * s ≤ d + 1) &&
    decide (d < rayDR s j) && !(decide (s = 2) && decide (d = 7))

theorem finList_complete_b : (List.range 11).all (fun s => (List.range 21).all (fun j =>
    (List.range 64).all (fun d => !finCond s j d || decide ((s, j, d) ∈ finList)))) = true := by
  decide +kernel

theorem finList_complete (s j d : ℕ) (hs : s < 11) (hj : j < 21) (hd : d < 64)
    (hc : finCond s j d = true) : (s, j, d) ∈ finList := by
  have h := finList_complete_b
  simp only [List.all_eq_true, List.mem_range] at h
  have := h s hs j hj d hd
  rw [hc] at this
  simpa using this

theorem finList_row : ∀ x ∈ finList, ∃ (ws cs : List (List (List ℕ))) (rt : List (ℕ × ℕ × ℕ))
    (ps : List (ℚ × ℚ × ℕ)), finRowOk x.1 x.2.2 x.2.1 ws cs rt ps = true := by
  intro x hx
  simp only [finList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, _, _, _, fin02_2_9⟩, ⟨_, _, _, _, fin02_2_11⟩, ⟨_, _, _, _, fin02_2_13⟩, ⟨_, _, _, _, fin02_3_9⟩, ⟨_, _, _, _, fin02_3_11⟩, ⟨_, _, _, _, fin02_3_13⟩, ⟨_, _, _, _, fin02_4_9⟩, ⟨_, _, _, _, fin02_4_11⟩, ⟨_, _, _, _, fin03_2_11⟩, ⟨_, _, _, _, fin03_2_13⟩, ⟨_, _, _, _, fin03_2_15⟩, ⟨_, _, _, _, fin03_3_11⟩, ⟨_, _, _, _, fin03_3_13⟩, ⟨_, _, _, _, fin03_3_15⟩, ⟨_, _, _, _, fin03_3_17⟩, ⟨_, _, _, _, fin03_4_11⟩, ⟨_, _, _, _, fin03_4_13⟩, ⟨_, _, _, _, fin03_4_15⟩, ⟨_, _, _, _, fin03_5_11⟩, ⟨_, _, _, _, fin03_6_11⟩, ⟨_, _, _, _, fin04_2_13⟩, ⟨_, _, _, _, fin04_2_15⟩, ⟨_, _, _, _, fin04_2_17⟩, ⟨_, _, _, _, fin04_3_13⟩, ⟨_, _, _, _, fin04_3_15⟩, ⟨_, _, _, _, fin04_3_17⟩, ⟨_, _, _, _, fin04_3_19⟩, ⟨_, _, _, _, fin04_4_13⟩, ⟨_, _, _, _, fin04_4_15⟩, ⟨_, _, _, _, fin04_4_17⟩, ⟨_, _, _, _, fin04_4_19⟩, ⟨_, _, _, _, fin04_5_13⟩, ⟨_, _, _, _, fin04_5_15⟩, ⟨_, _, _, _, fin04_5_17⟩, ⟨_, _, _, _, fin04_6_13⟩, ⟨_, _, _, _, fin05_2_17⟩, ⟨_, _, _, _, fin05_2_19⟩, ⟨_, _, _, _, fin05_3_17⟩, ⟨_, _, _, _, fin05_3_19⟩, ⟨_, _, _, _, fin05_3_21⟩, ⟨_, _, _, _, fin05_4_17⟩, ⟨_, _, _, _, fin05_4_19⟩, ⟨_, _, _, _, fin05_4_21⟩, ⟨_, _, _, _, fin05_4_23⟩, ⟨_, _, _, _, fin05_5_17⟩, ⟨_, _, _, _, fin05_5_19⟩, ⟨_, _, _, _, fin05_5_21⟩, ⟨_, _, _, _, fin05_5_23⟩, ⟨_, _, _, _, fin05_6_17⟩, ⟨_, _, _, _, fin05_6_19⟩, ⟨_, _, _, _, fin06_2_21⟩, ⟨_, _, _, _, fin06_3_21⟩, ⟨_, _, _, _, fin06_3_23⟩, ⟨_, _, _, _, fin06_4_21⟩, ⟨_, _, _, _, fin06_4_23⟩, ⟨_, _, _, _, fin06_4_25⟩, ⟨_, _, _, _, fin06_5_21⟩, ⟨_, _, _, _, fin06_5_23⟩, ⟨_, _, _, _, fin06_5_25⟩, ⟨_, _, _, _, fin06_6_21⟩, ⟨_, _, _, _, fin06_6_23⟩, ⟨_, _, _, _, fin06_7_21⟩, ⟨_, _, _, _, fin07_3_25⟩, ⟨_, _, _, _, fin07_4_25⟩, ⟨_, _, _, _, fin07_4_27⟩, ⟨_, _, _, _, fin07_4_29⟩, ⟨_, _, _, _, fin07_5_25⟩, ⟨_, _, _, _, fin07_5_27⟩, ⟨_, _, _, _, fin07_5_29⟩, ⟨_, _, _, _, fin07_6_25⟩, ⟨_, _, _, _, fin07_6_27⟩, ⟨_, _, _, _, fin07_7_25⟩, ⟨_, _, _, _, fin08_3_27⟩, ⟨_, _, _, _, fin08_4_27⟩, ⟨_, _, _, _, fin08_4_29⟩, ⟨_, _, _, _, fin08_5_27⟩, ⟨_, _, _, _, fin08_5_29⟩, ⟨_, _, _, _, fin08_6_27⟩, ⟨_, _, _, _, fin08_6_29⟩, ⟨_, _, _, _, fin08_7_27⟩, ⟨_, _, _, _, fin08_7_29⟩, ⟨_, _, _, _, fin09_4_31⟩, ⟨_, _, _, _, fin09_5_31⟩, ⟨_, _, _, _, fin09_5_33⟩, ⟨_, _, _, _, fin09_6_31⟩, ⟨_, _, _, _, fin09_6_33⟩, ⟨_, _, _, _, fin09_7_31⟩, ⟨_, _, _, _, fin10_6_35⟩, ⟨_, _, _, _, fin10_7_35⟩]

theorem finite_rows_mem {s d j : ℕ} (hs2 : 2 ≤ s) (hs : s ≤ 10) (hd : 5 ≤ d) (hodd : d % 2 = 1)
    (h7 : 7 * s ≤ 2 * d + 2) (hj2 : 2 ≤ j) (hjs : j ≤ 2 * s) (hph : 2 * j ≤ d + 1)
    (hrk : j + 2 * s ≤ d + 1) (hr : d < rayDR s j) (h27 : ¬(s = 2 ∧ d = 7)) :
    (s, j, d) ∈ finList :=
  finList_complete s j d (by omega) (by omega)
    (by have := rayDR_small s (by omega) j (by omega); omega) (by
      have h27' : ¬(s = 2 ∧ d = 7) := h27
      simp only [finCond, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs2, hd⟩, hodd⟩, h7⟩, hj2⟩, hjs⟩, hph⟩, hrk⟩, hr⟩, ?_⟩
      by_cases h2 : s = 2
      · exact Or.inr fun h7' => h27' ⟨h2, h7'⟩
      · exact Or.inl h2)

/-- **The finite bridge** (the rows `(2, 7)` are excluded from it). -/
theorem finiteBridge.{u} : FiniteBridge.{u} := by
  refine ⟨?_, ?_⟩
  · intro E B R _ _ _ _ _ _ net d j hs hd hodd h2 h7 hj2 hjs hph hrk hfin t ht0 ht1
    by_cases h1 : Fintype.card B = 1
    · exact (one_block_bridge net.toPhysicalIncidence h1 d j hd hodd hj2 hjs).1 t ht0 ht1
    have hs2 : 2 ≤ Fintype.card B := by
      have : 0 < Fintype.card B := by omega
      omega
    have hr : d < rayDR (Fintype.card B) j := hfin.resolve_left h1
    obtain ⟨ws, cs, rt, ps, hok⟩ := finList_row _
      (finite_rows_mem hs2 hs hd hodd h7 hj2 hjs hph hrk hr h2)
    exact (finite_row _ _ _ ws cs rt ps hok net.toPhysicalIncidence rfl).1 t ht0 ht1
  · intro E B R _ _ _ _ _ _ net d j hs hd hodd h2 h7 hj2 hjs hph hrk hfin h h0 h1'
    by_cases h1 : Fintype.card B = 1
    · exact (one_block_bridge net.toPhysicalIncidence h1 d j hd hodd hj2 hjs).2 h h0 h1'
    have hs2 : 2 ≤ Fintype.card B := by
      have : 0 < Fintype.card B := by omega
      omega
    have hr : d < rayDR (Fintype.card B) j := hfin.resolve_left h1
    obtain ⟨ws, cs, rt, ps, hok⟩ := finList_row _
      (finite_rows_mem hs2 hs hd hodd h7 hj2 hjs hph hrk hr h2)
    exact (finite_row _ _ _ ws cs rt ps hok net.toPhysicalIncidence rfl).2 h h0 h1'

/-- **Paper 1 from the warm window and the rows `(2, 7)`.** -/
theorem paper1_of_warm_and_27.{u} (hw : WarmObligation.{u} paper1Target)
    (h27r : Rescue27.{u} (1147 / 12500)) (h27d : Redirection27.{u} (1147 / 12500)) :
    RescueReserve.{u} paper1Target Set.univ ∧ RedirectionReserve.{u} paper1Target Set.univ :=
  paper1_of_warm_and_finite hw finiteBridge h27r h27d

end PoissonReserve.Paper1.RayCert
