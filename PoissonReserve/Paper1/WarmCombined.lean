module

public import PoissonReserve.Paper1.WarmAtlas
public import PoissonReserve.Paper1.WarmAdaptive

/-!
# The warm window from records of both kinds

The covering tree of `WarmAtlas` names boxes; here each box carries either a warm record (`WRec`,
`warm_record`) or an adaptive record (`ARec`, `arec_record`), whose box is that of `ARec.base`.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open R019 R018

def warmBoxes (rs : List WRec) (as : List ARec) : List WRec := rs ++ as.map ARec.base

/-- **The warm window from warm and adaptive records.** -/
theorem warm_of_atlas2.{u} (rs : List WRec) (as : List ARec) (hr : rs.all recOK = true)
    (ha : as.all arecOK = true) (t : CovTree) (hcov : covOK (warmBoxes rs as) regAll t = true) :
    WarmObligation.{u} paper1Target := by
  intro E B _ _ _ _ net d j hs _ hds hj hjs _ u hu0 hu1
  have hs0 : 0 < (Fintype.card B : ℝ) := by
    have : (48 : ℝ) ≤ Fintype.card B := by exact_mod_cast hs
    linarith
  obtain ⟨hreg, hc1, hc2⟩ := net_inReg net hs0
  obtain ⟨R, hR, e1, e2, e3, e4, e5, e6⟩ :=
    covOK_sound (warmBoxes rs as) t regAll hcov _ _ _ hreg hc1 hc2
  rcases List.mem_append.1 hR with hR | hR
  · have hok : recOK R = true := List.all_eq_true.1 hr R hR
    exact warm_record hok net ⟨e3, e4, e1, e2, e5⟩ e6 d j hs hds hj hjs u hu0 hu1
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hR
    have hok : arecOK A = true := List.all_eq_true.1 ha A hA
    exact arec_record hok net ⟨e3, e4, e1, e2, e5⟩ e6 d j hs hds hj hjs u hu0 hu1

end PoissonReserve.Paper1
