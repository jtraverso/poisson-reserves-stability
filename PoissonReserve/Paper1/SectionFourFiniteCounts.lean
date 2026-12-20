module

public import PoissonReserve.Paper1.BridgeFiniteAll
public import PoissonReserve.Paper1.BridgeFiniteRoute

@[expose] public section

/-! Counts for the checked finite bridge, independent of the warm atlas. -/

namespace PoissonReserve.Paper1.SectionFour

open RayCert

set_option maxRecDepth 100000

theorem finList_length : RayCert.finList.length = 89 := by decide +kernel

theorem rayData_lengths :
    (List.range 48).all (fun s => decide (s < 2) ||
      decide ((RayCert.rayData s).2.2.2.length = 2 * s - 1)) = true := by decide +kernel

theorem rayData_total :
    ((List.range 46).map fun k => (RayCert.rayData (k + 2)).2.2.2.length).sum = 2208 := by
  decide +kernel

theorem rootTab_length : RayCert.rootTab.length = 18 := by decide +kernel

structure CheckedBridgeRow where
  key : ℕ × ℕ × ℕ
  intervals : List (ℚ × ℚ × ℕ)
  checked : ∃ ws cs routes, finRowOk key.1 key.2.2 key.2.1 ws cs routes intervals = true

private def checkedBridgeRow {s d j : ℕ} {ws cs : List (List (List ℕ))}
    {routes : List (ℕ × ℕ × ℕ)} {pieces : List (ℚ × ℚ × ℕ)}
    (h : finRowOk s d j ws cs routes pieces = true) : CheckedBridgeRow :=
  ⟨(s, j, d), pieces, ⟨ws, cs, routes, h⟩⟩

noncomputable def finiteBridgeRows : List CheckedBridgeRow :=
  [checkedBridgeRow fin02_2_9, checkedBridgeRow fin02_2_11, checkedBridgeRow fin02_2_13,
    checkedBridgeRow fin02_3_9, checkedBridgeRow fin02_3_11, checkedBridgeRow fin02_3_13,
    checkedBridgeRow fin02_4_9, checkedBridgeRow fin02_4_11, checkedBridgeRow fin03_2_11,
    checkedBridgeRow fin03_2_13, checkedBridgeRow fin03_2_15, checkedBridgeRow fin03_3_11,
    checkedBridgeRow fin03_3_13, checkedBridgeRow fin03_3_15, checkedBridgeRow fin03_3_17,
    checkedBridgeRow fin03_4_11, checkedBridgeRow fin03_4_13, checkedBridgeRow fin03_4_15,
    checkedBridgeRow fin03_5_11, checkedBridgeRow fin03_6_11, checkedBridgeRow fin04_2_13,
    checkedBridgeRow fin04_2_15, checkedBridgeRow fin04_2_17, checkedBridgeRow fin04_3_13,
    checkedBridgeRow fin04_3_15, checkedBridgeRow fin04_3_17, checkedBridgeRow fin04_3_19,
    checkedBridgeRow fin04_4_13, checkedBridgeRow fin04_4_15, checkedBridgeRow fin04_4_17,
    checkedBridgeRow fin04_4_19, checkedBridgeRow fin04_5_13, checkedBridgeRow fin04_5_15,
    checkedBridgeRow fin04_5_17, checkedBridgeRow fin04_6_13, checkedBridgeRow fin05_2_17,
    checkedBridgeRow fin05_2_19, checkedBridgeRow fin05_3_17, checkedBridgeRow fin05_3_19,
    checkedBridgeRow fin05_3_21, checkedBridgeRow fin05_4_17, checkedBridgeRow fin05_4_19,
    checkedBridgeRow fin05_4_21, checkedBridgeRow fin05_4_23, checkedBridgeRow fin05_5_17,
    checkedBridgeRow fin05_5_19, checkedBridgeRow fin05_5_21, checkedBridgeRow fin05_5_23,
    checkedBridgeRow fin05_6_17, checkedBridgeRow fin05_6_19, checkedBridgeRow fin06_2_21,
    checkedBridgeRow fin06_3_21, checkedBridgeRow fin06_3_23, checkedBridgeRow fin06_4_21,
    checkedBridgeRow fin06_4_23, checkedBridgeRow fin06_4_25, checkedBridgeRow fin06_5_21,
    checkedBridgeRow fin06_5_23, checkedBridgeRow fin06_5_25, checkedBridgeRow fin06_6_21,
    checkedBridgeRow fin06_6_23, checkedBridgeRow fin06_7_21, checkedBridgeRow fin07_3_25,
    checkedBridgeRow fin07_4_25, checkedBridgeRow fin07_4_27, checkedBridgeRow fin07_4_29,
    checkedBridgeRow fin07_5_25, checkedBridgeRow fin07_5_27, checkedBridgeRow fin07_5_29,
    checkedBridgeRow fin07_6_25, checkedBridgeRow fin07_6_27, checkedBridgeRow fin07_7_25,
    checkedBridgeRow fin08_3_27, checkedBridgeRow fin08_4_27, checkedBridgeRow fin08_4_29,
    checkedBridgeRow fin08_5_27, checkedBridgeRow fin08_5_29, checkedBridgeRow fin08_6_27,
    checkedBridgeRow fin08_6_29, checkedBridgeRow fin08_7_27, checkedBridgeRow fin08_7_29,
    checkedBridgeRow fin09_4_31, checkedBridgeRow fin09_5_31, checkedBridgeRow fin09_5_33,
    checkedBridgeRow fin09_6_31, checkedBridgeRow fin09_6_33, checkedBridgeRow fin09_7_31,
    checkedBridgeRow fin10_6_35, checkedBridgeRow fin10_7_35]

theorem finiteBridgeRows_keys : finiteBridgeRows.map (·.key) = finList := by decide +kernel

theorem finiteBridgeRows_interval_count :
    (finiteBridgeRows.map (·.intervals.length)).sum = 897 := by decide +kernel

end PoissonReserve.Paper1.SectionFour
