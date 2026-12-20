module

public import PoissonReserve.Paper1.WarmCombined
public import PoissonReserve.Paper1.WarmVertex

/-!
# The warm window from warm, adaptive and vertex records

`warm_of_atlas3` extends `warm_of_atlas2` with the vertex records (`VRec`, `vrec_record`):
each box of the covering tree carries a warm record, an adaptive record or a vertex record.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1
open R019 R018

/-- The box of a vertex record, as a warm record (only its box is read). -/
def VRec.base (V : VRec) : WRec :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, [], [], [], 0⟩, [], V.b0, V.b1, V.q0, V.q1, V.rlo, V.rhi, false, dummyBC,
    false, 0⟩

def warmBoxes3 (rs : List WRec) (as : List ARec) (vs : List VRec) : List WRec :=
  warmBoxes rs as ++ vs.map VRec.base

/-- **The warm window from warm, adaptive and vertex records.** -/
theorem warm_of_atlas3.{u} (rs : List WRec) (as : List ARec) (vs : List VRec)
    (hr : rs.all recOK = true) (ha : as.all arecOK = true) (hv : vs.all vrecOK = true)
    (t : CovTree) (hcov : covOK (warmBoxes3 rs as vs) regAll t = true) :
    WarmObligation.{u} paper1Target := by
  intro E B _ _ _ _ net d j hs _ hds hj hjs _ u hu0 hu1
  have hs0 : 0 < (Fintype.card B : ℝ) := by
    have : (48 : ℝ) ≤ Fintype.card B := by exact_mod_cast hs
    linarith
  obtain ⟨hreg, hc1, hc2⟩ := net_inReg net hs0
  obtain ⟨R, hR, e1, e2, e3, e4, e5, e6⟩ :=
    covOK_sound (warmBoxes3 rs as vs) t regAll hcov _ _ _ hreg hc1 hc2
  rcases List.mem_append.1 hR with hR | hR
  · rcases List.mem_append.1 hR with hR | hR
    · have hok : recOK R = true := List.all_eq_true.1 hr R hR
      exact warm_record hok net ⟨e3, e4, e1, e2, e5⟩ e6 d j hs hds hj hjs u hu0 hu1
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hR
      have hok : arecOK A = true := List.all_eq_true.1 ha A hA
      exact arec_record hok net ⟨e3, e4, e1, e2, e5⟩ e6 d j hs hds hj hjs u hu0 hu1
  · obtain ⟨V, hV, rfl⟩ := List.mem_map.1 hR
    have hok : vrecOK V = true := List.all_eq_true.1 hv V hV
    exact vrec_record hok net e1 e2 e3 e4 e5 e6 d j hs hds hj hjs u hu0 hu1

end PoissonReserve.Paper1
