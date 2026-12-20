module

public import PoissonReserve.Paper1.WarmMerge2.Tree

@[expose] public section

namespace PoissonReserve.Paper1.SectionFour

private def coverageCounts : CovTree → ℕ × ℕ
  | .leaf _ => (1, 0)
  | .empty => (0, 1)
  | .split _ _ left right =>
    let l := coverageCounts left
    let r := coverageCounts right
    (l.1 + r.1, l.2 + r.2)

theorem warmTreeCounts : coverageCounts WarmMerge2.warmTree2 = (1698, 0) := by decide +kernel

private def leafIndices : CovTree → List ℕ
  | .leaf i => [i]
  | .empty => []
  | .split _ _ left right => leafIndices left ++ leafIndices right

private def recordMask : CovTree → ℕ
  | .leaf i => 2 ^ i
  | .empty => 0
  | .split _ _ left right => recordMask left ||| recordMask right

private theorem recordMask_spec (tree : CovTree) (i : ℕ) :
    (recordMask tree).testBit i = true ↔ i ∈ leafIndices tree := by
  induction tree with
  | leaf k => simp [recordMask, leafIndices, Nat.testBit_two_pow, eq_comm]
  | empty => simp [recordMask, leafIndices]
  | split _ _ left right hl hr => simp [recordMask, leafIndices, hl, hr, Bool.or_eq_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem warmTreeMask : recordMask WarmMerge2.warmTree2 = 2 ^ 866 - 1 := by decide +kernel

/-- Exactly the 866 valid record indices appear among the leaves. -/
theorem warmTreeUsedRecords (i : ℕ) : i ∈ leafIndices WarmMerge2.warmTree2 ↔ i < 866 := by
  rw [← recordMask_spec, warmTreeMask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

end PoissonReserve.Paper1.SectionFour
