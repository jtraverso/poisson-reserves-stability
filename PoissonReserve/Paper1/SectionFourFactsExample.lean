module

public import PoissonReserve.Paper1.WarmMerge2.W001

@[expose] public section

/-!
# §4.5: the example record of the warm atlas

The record `WarmMerge2.rec_053b0d80c437` (one of the warm records kept in the atlas of
`Final2.lean`; also present in `WarmData` and in the atlas of `Final.lean`) has the box
`B/s ∈ [9/16, 3/4]`, `Y/s ∈ [0, 1/2]`, `Δ/s ∈ [0, 2]`, no private credit, the profile
`A + B t + ∑ c_i (t - b_i)_+` with `A = 55081611/5000000000`, `B = -6795061/50000000` and `22`
hinges, `32` depth cells and `23` pieces of the `t`-axis.
-/

namespace PoissonReserve.Paper1.SectionFour
open PoissonReserve.Paper1

noncomputable def exRec : WRec := WarmMerge2.rec_053b0d80c437

theorem exRec_box : exRec.b0 = 9/16 ∧ exRec.b1 = 3/4 ∧ exRec.q0 = 0 ∧ exRec.q1 = 1/2 ∧
    exRec.rlo = 0 ∧ exRec.rhi = 2 ∧ exRec.weighted = false := by decide +kernel

theorem exRec_profile : exRec.cert.g = 18351/200000 ∧ exRec.cert.S0 = 48 ∧
    exRec.cert.A = 55081611/5000000000 ∧ exRec.cert.B = -6795061/50000000 := by decide +kernel

theorem exRec_hinges : exRec.cert.hs.length = 22 := by decide +kernel

theorem exRec_cells : exRec.tcells.length = 32 := by decide +kernel

theorem exRec_pieces : exRec.cert.pieces.length = 23 := by decide +kernel

end PoissonReserve.Paper1.SectionFour
