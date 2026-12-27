module

public import PoissonReserve.Paper1.WarmMerge2.Base

@[expose] public section

/-! The coverage check of the re-covered atlas and the warm obligation. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace PoissonReserve.Paper1.WarmMerge2
open PoissonReserve.Paper1

private theorem joinCover (g : Reg) (axis : ℕ) (cut : ℚ) (low high : CovTree)
    (hl : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (g.lo axis cut) low = true)
    (hh : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (g.hi axis cut) high = true) :
    covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) g (.split axis cut low high) = true := by
  simp only [covOK, Bool.and_eq_true]
  exact ⟨hl, hh⟩

private theorem warmSubtree00_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.lo (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 0 (207/512 : ℚ)) warmSubtree00 = true := by
  decide +kernel

private theorem warmSubtree01_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.hi (Reg.lo (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 0 (207/512 : ℚ)) 1 (1/128 : ℚ)) warmSubtree01 = true := by
  decide +kernel

private theorem warmSubtree02_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.hi (Reg.lo (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 0 (207/512 : ℚ)) 1 (1/128 : ℚ)) warmSubtree02 = true := by
  decide +kernel

private theorem warmSubtree03_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.lo (Reg.hi (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 1 (3/256 : ℚ)) 1 (1/128 : ℚ)) warmSubtree03 = true := by
  decide +kernel

private theorem warmSubtree04_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.lo (Reg.hi (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 1 (3/256 : ℚ)) 1 (1/128 : ℚ)) warmSubtree04 = true := by
  decide +kernel

private theorem warmSubtree05_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.hi (Reg.hi (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 1 (3/256 : ℚ)) 1 (27/2048 : ℚ)) warmSubtree05 = true := by
  decide +kernel

private theorem warmSubtree06_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.hi (Reg.hi (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 1 (3/256 : ℚ)) 1 (27/2048 : ℚ)) warmSubtree06 = true := by
  decide +kernel

private theorem warmSubtree07_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.lo (Reg.lo (Reg.lo (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 1 (5/512 : ℚ)) 1 (3/512 : ℚ)) 1 (9/2048 : ℚ)) warmSubtree07 = true := by
  decide +kernel

private theorem warmSubtree08_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.lo (Reg.lo (Reg.lo (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 1 (5/512 : ℚ)) 1 (3/512 : ℚ)) 1 (9/2048 : ℚ)) warmSubtree08 = true := by
  decide +kernel

private theorem warmSubtree09_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.lo (Reg.lo (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 1 (5/512 : ℚ)) 1 (3/512 : ℚ)) warmSubtree09 = true := by
  decide +kernel

private theorem warmSubtree10_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.hi (Reg.lo (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 1 (5/512 : ℚ)) 1 (13/1024 : ℚ)) warmSubtree10 = true := by
  decide +kernel

private theorem warmSubtree11_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.hi (Reg.lo (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 1 (5/512 : ℚ)) 1 (13/1024 : ℚ)) warmSubtree11 = true := by
  decide +kernel

private theorem warmSubtree12_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.lo (Reg.hi (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 0 (885/2048 : ℚ)) 1 (9/1024 : ℚ)) warmSubtree12 = true := by
  decide +kernel

private theorem warmSubtree13_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.lo (Reg.hi (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 0 (885/2048 : ℚ)) 1 (9/1024 : ℚ)) warmSubtree13 = true := by
  decide +kernel

private theorem warmSubtree14_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.hi (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 0 (885/2048 : ℚ)) warmSubtree14 = true := by
  decide +kernel

private theorem warmSubtree15_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.lo (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (5/128 : ℚ)) warmSubtree15 = true := by
  decide +kernel

private theorem warmSubtree16_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.hi (Reg.lo (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (5/128 : ℚ)) 2 (11/4000 : ℚ)) warmSubtree16 = true := by
  decide +kernel

private theorem warmSubtree17_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.hi (Reg.lo (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (5/128 : ℚ)) 2 (11/4000 : ℚ)) warmSubtree17 = true := by
  decide +kernel

private theorem warmSubtree18_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.lo (Reg.hi (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (3/128 : ℚ)) 0 (855/2048 : ℚ)) warmSubtree18 = true := by
  decide +kernel

private theorem warmSubtree19_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.lo (Reg.hi (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (3/128 : ℚ)) 0 (855/2048 : ℚ)) warmSubtree19 = true := by
  decide +kernel

private theorem warmSubtree20_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.hi (Reg.hi (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (3/128 : ℚ)) 1 (7/256 : ℚ)) warmSubtree20 = true := by
  decide +kernel

private theorem warmSubtree21_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.hi (Reg.hi (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (3/128 : ℚ)) 1 (7/256 : ℚ)) warmSubtree21 = true := by
  decide +kernel

private theorem warmSubtree22_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.lo (Reg.lo (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 1 (51/2048 : ℚ)) 2 (23/8000 : ℚ)) warmSubtree22 = true := by
  decide +kernel

private theorem warmSubtree23_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.lo (Reg.lo (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 1 (51/2048 : ℚ)) 2 (23/8000 : ℚ)) warmSubtree23 = true := by
  decide +kernel

private theorem warmSubtree24_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.hi (Reg.lo (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 1 (51/2048 : ℚ)) 1 (27/1024 : ℚ)) warmSubtree24 = true := by
  decide +kernel

private theorem warmSubtree25_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.hi (Reg.lo (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 1 (51/2048 : ℚ)) 1 (27/1024 : ℚ)) warmSubtree25 = true := by
  decide +kernel

private theorem warmSubtree26_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.lo (Reg.hi (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (441/1024 : ℚ)) 1 (3/128 : ℚ)) warmSubtree26 = true := by
  decide +kernel

private theorem warmSubtree27_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.lo (Reg.hi (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (441/1024 : ℚ)) 1 (3/128 : ℚ)) warmSubtree27 = true := by
  decide +kernel

private theorem warmSubtree28_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.lo (Reg.hi (Reg.hi (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (441/1024 : ℚ)) 1 (7/256 : ℚ)) warmSubtree28 = true := by
  decide +kernel

private theorem warmSubtree29_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) (Reg.hi (Reg.hi (Reg.hi (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (441/1024 : ℚ)) 1 (7/256 : ℚ)) warmSubtree29 = true := by
  decide +kernel

theorem warmTree2_ok : covOK (warmBoxes3 warmRecs2 adRecs2 vRecs2) regAll warmTree2 = true := by
  exact (joinCover regAll 1 (1/64 : ℚ) (CovTree.split 0 (1737/4096 : ℚ) (CovTree.split 0 (429/1024 : ℚ) (CovTree.split 0 (207/512 : ℚ) warmSubtree00 (CovTree.split 1 (1/128 : ℚ) warmSubtree01 warmSubtree02)) (CovTree.split 1 (3/256 : ℚ) (CovTree.split 1 (1/128 : ℚ) warmSubtree03 warmSubtree04) (CovTree.split 1 (27/2048 : ℚ) warmSubtree05 warmSubtree06))) (CovTree.split 0 (219/512 : ℚ) (CovTree.split 1 (5/512 : ℚ) (CovTree.split 1 (3/512 : ℚ) (CovTree.split 1 (9/2048 : ℚ) warmSubtree07 warmSubtree08) warmSubtree09) (CovTree.split 1 (13/1024 : ℚ) warmSubtree10 warmSubtree11)) (CovTree.split 0 (885/2048 : ℚ) (CovTree.split 1 (9/1024 : ℚ) warmSubtree12 warmSubtree13) warmSubtree14))) (CovTree.split 0 (27/64 : ℚ) (CovTree.split 0 (207/512 : ℚ) (CovTree.split 1 (5/128 : ℚ) warmSubtree15 (CovTree.split 2 (11/4000 : ℚ) warmSubtree16 warmSubtree17)) (CovTree.split 1 (3/128 : ℚ) (CovTree.split 0 (855/2048 : ℚ) warmSubtree18 warmSubtree19) (CovTree.split 1 (7/256 : ℚ) warmSubtree20 warmSubtree21))) (CovTree.split 0 (1737/4096 : ℚ) (CovTree.split 1 (51/2048 : ℚ) (CovTree.split 2 (23/8000 : ℚ) warmSubtree22 warmSubtree23) (CovTree.split 1 (27/1024 : ℚ) warmSubtree24 warmSubtree25)) (CovTree.split 0 (441/1024 : ℚ) (CovTree.split 1 (3/128 : ℚ) warmSubtree26 warmSubtree27) (CovTree.split 1 (7/256 : ℚ) warmSubtree28 warmSubtree29))))
    (joinCover (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ) (CovTree.split 0 (429/1024 : ℚ) (CovTree.split 0 (207/512 : ℚ) warmSubtree00 (CovTree.split 1 (1/128 : ℚ) warmSubtree01 warmSubtree02)) (CovTree.split 1 (3/256 : ℚ) (CovTree.split 1 (1/128 : ℚ) warmSubtree03 warmSubtree04) (CovTree.split 1 (27/2048 : ℚ) warmSubtree05 warmSubtree06))) (CovTree.split 0 (219/512 : ℚ) (CovTree.split 1 (5/512 : ℚ) (CovTree.split 1 (3/512 : ℚ) (CovTree.split 1 (9/2048 : ℚ) warmSubtree07 warmSubtree08) warmSubtree09) (CovTree.split 1 (13/1024 : ℚ) warmSubtree10 warmSubtree11)) (CovTree.split 0 (885/2048 : ℚ) (CovTree.split 1 (9/1024 : ℚ) warmSubtree12 warmSubtree13) warmSubtree14))
    (joinCover (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ) (CovTree.split 0 (207/512 : ℚ) warmSubtree00 (CovTree.split 1 (1/128 : ℚ) warmSubtree01 warmSubtree02)) (CovTree.split 1 (3/256 : ℚ) (CovTree.split 1 (1/128 : ℚ) warmSubtree03 warmSubtree04) (CovTree.split 1 (27/2048 : ℚ) warmSubtree05 warmSubtree06))
    (joinCover (Reg.lo (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 0 (207/512 : ℚ) warmSubtree00 (CovTree.split 1 (1/128 : ℚ) warmSubtree01 warmSubtree02)
    warmSubtree00_ok
    (joinCover (Reg.hi (Reg.lo (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 0 (207/512 : ℚ)) 1 (1/128 : ℚ) warmSubtree01 warmSubtree02
    warmSubtree01_ok
    warmSubtree02_ok))
    (joinCover (Reg.hi (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 1 (3/256 : ℚ) (CovTree.split 1 (1/128 : ℚ) warmSubtree03 warmSubtree04) (CovTree.split 1 (27/2048 : ℚ) warmSubtree05 warmSubtree06)
    (joinCover (Reg.lo (Reg.hi (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 1 (3/256 : ℚ)) 1 (1/128 : ℚ) warmSubtree03 warmSubtree04
    warmSubtree03_ok
    warmSubtree04_ok)
    (joinCover (Reg.hi (Reg.hi (Reg.lo (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (429/1024 : ℚ)) 1 (3/256 : ℚ)) 1 (27/2048 : ℚ) warmSubtree05 warmSubtree06
    warmSubtree05_ok
    warmSubtree06_ok)))
    (joinCover (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ) (CovTree.split 1 (5/512 : ℚ) (CovTree.split 1 (3/512 : ℚ) (CovTree.split 1 (9/2048 : ℚ) warmSubtree07 warmSubtree08) warmSubtree09) (CovTree.split 1 (13/1024 : ℚ) warmSubtree10 warmSubtree11)) (CovTree.split 0 (885/2048 : ℚ) (CovTree.split 1 (9/1024 : ℚ) warmSubtree12 warmSubtree13) warmSubtree14)
    (joinCover (Reg.lo (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 1 (5/512 : ℚ) (CovTree.split 1 (3/512 : ℚ) (CovTree.split 1 (9/2048 : ℚ) warmSubtree07 warmSubtree08) warmSubtree09) (CovTree.split 1 (13/1024 : ℚ) warmSubtree10 warmSubtree11)
    (joinCover (Reg.lo (Reg.lo (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 1 (5/512 : ℚ)) 1 (3/512 : ℚ) (CovTree.split 1 (9/2048 : ℚ) warmSubtree07 warmSubtree08) warmSubtree09
    (joinCover (Reg.lo (Reg.lo (Reg.lo (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 1 (5/512 : ℚ)) 1 (3/512 : ℚ)) 1 (9/2048 : ℚ) warmSubtree07 warmSubtree08
    warmSubtree07_ok
    warmSubtree08_ok)
    warmSubtree09_ok)
    (joinCover (Reg.hi (Reg.lo (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 1 (5/512 : ℚ)) 1 (13/1024 : ℚ) warmSubtree10 warmSubtree11
    warmSubtree10_ok
    warmSubtree11_ok))
    (joinCover (Reg.hi (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 0 (885/2048 : ℚ) (CovTree.split 1 (9/1024 : ℚ) warmSubtree12 warmSubtree13) warmSubtree14
    (joinCover (Reg.lo (Reg.hi (Reg.hi (Reg.lo regAll 1 (1/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (219/512 : ℚ)) 0 (885/2048 : ℚ)) 1 (9/1024 : ℚ) warmSubtree12 warmSubtree13
    warmSubtree12_ok
    warmSubtree13_ok)
    warmSubtree14_ok)))
    (joinCover (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ) (CovTree.split 0 (207/512 : ℚ) (CovTree.split 1 (5/128 : ℚ) warmSubtree15 (CovTree.split 2 (11/4000 : ℚ) warmSubtree16 warmSubtree17)) (CovTree.split 1 (3/128 : ℚ) (CovTree.split 0 (855/2048 : ℚ) warmSubtree18 warmSubtree19) (CovTree.split 1 (7/256 : ℚ) warmSubtree20 warmSubtree21))) (CovTree.split 0 (1737/4096 : ℚ) (CovTree.split 1 (51/2048 : ℚ) (CovTree.split 2 (23/8000 : ℚ) warmSubtree22 warmSubtree23) (CovTree.split 1 (27/1024 : ℚ) warmSubtree24 warmSubtree25)) (CovTree.split 0 (441/1024 : ℚ) (CovTree.split 1 (3/128 : ℚ) warmSubtree26 warmSubtree27) (CovTree.split 1 (7/256 : ℚ) warmSubtree28 warmSubtree29)))
    (joinCover (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ) (CovTree.split 1 (5/128 : ℚ) warmSubtree15 (CovTree.split 2 (11/4000 : ℚ) warmSubtree16 warmSubtree17)) (CovTree.split 1 (3/128 : ℚ) (CovTree.split 0 (855/2048 : ℚ) warmSubtree18 warmSubtree19) (CovTree.split 1 (7/256 : ℚ) warmSubtree20 warmSubtree21))
    (joinCover (Reg.lo (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (5/128 : ℚ) warmSubtree15 (CovTree.split 2 (11/4000 : ℚ) warmSubtree16 warmSubtree17)
    warmSubtree15_ok
    (joinCover (Reg.hi (Reg.lo (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (5/128 : ℚ)) 2 (11/4000 : ℚ) warmSubtree16 warmSubtree17
    warmSubtree16_ok
    warmSubtree17_ok))
    (joinCover (Reg.hi (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (3/128 : ℚ) (CovTree.split 0 (855/2048 : ℚ) warmSubtree18 warmSubtree19) (CovTree.split 1 (7/256 : ℚ) warmSubtree20 warmSubtree21)
    (joinCover (Reg.lo (Reg.hi (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (3/128 : ℚ)) 0 (855/2048 : ℚ) warmSubtree18 warmSubtree19
    warmSubtree18_ok
    warmSubtree19_ok)
    (joinCover (Reg.hi (Reg.hi (Reg.lo (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (207/512 : ℚ)) 1 (3/128 : ℚ)) 1 (7/256 : ℚ) warmSubtree20 warmSubtree21
    warmSubtree20_ok
    warmSubtree21_ok)))
    (joinCover (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ) (CovTree.split 1 (51/2048 : ℚ) (CovTree.split 2 (23/8000 : ℚ) warmSubtree22 warmSubtree23) (CovTree.split 1 (27/1024 : ℚ) warmSubtree24 warmSubtree25)) (CovTree.split 0 (441/1024 : ℚ) (CovTree.split 1 (3/128 : ℚ) warmSubtree26 warmSubtree27) (CovTree.split 1 (7/256 : ℚ) warmSubtree28 warmSubtree29))
    (joinCover (Reg.lo (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 1 (51/2048 : ℚ) (CovTree.split 2 (23/8000 : ℚ) warmSubtree22 warmSubtree23) (CovTree.split 1 (27/1024 : ℚ) warmSubtree24 warmSubtree25)
    (joinCover (Reg.lo (Reg.lo (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 1 (51/2048 : ℚ)) 2 (23/8000 : ℚ) warmSubtree22 warmSubtree23
    warmSubtree22_ok
    warmSubtree23_ok)
    (joinCover (Reg.hi (Reg.lo (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 1 (51/2048 : ℚ)) 1 (27/1024 : ℚ) warmSubtree24 warmSubtree25
    warmSubtree24_ok
    warmSubtree25_ok))
    (joinCover (Reg.hi (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (441/1024 : ℚ) (CovTree.split 1 (3/128 : ℚ) warmSubtree26 warmSubtree27) (CovTree.split 1 (7/256 : ℚ) warmSubtree28 warmSubtree29)
    (joinCover (Reg.lo (Reg.hi (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (441/1024 : ℚ)) 1 (3/128 : ℚ) warmSubtree26 warmSubtree27
    warmSubtree26_ok
    warmSubtree27_ok)
    (joinCover (Reg.hi (Reg.hi (Reg.hi (Reg.hi regAll 1 (1/64 : ℚ)) 0 (27/64 : ℚ)) 0 (1737/4096 : ℚ)) 0 (441/1024 : ℚ)) 1 (7/256 : ℚ) warmSubtree28 warmSubtree29
    warmSubtree28_ok
    warmSubtree29_ok)))))

/-- **The warm window** `49/50 ≤ u ≤ 1`, from the re-covered atlas. -/
theorem warm_obligation2.{u} : WarmObligation.{u} paper1Target :=
  warm_of_atlas3 warmRecs2 adRecs2 vRecs2 warmRecs2_ok adRecs2_ok vRecs2_ok warmTree2 warmTree2_ok

end PoissonReserve.Paper1.WarmMerge2
