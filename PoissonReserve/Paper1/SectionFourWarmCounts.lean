module

public import PoissonReserve.Paper1.WarmMerge2.Base
public import PoissonReserve.Paper1.SectionFourWarmCoverageCounts

@[expose] public section

/-! Record and coverage counts for the atlas used by `Final2`. -/

namespace PoissonReserve.Paper1.SectionFour

open WarmMerge2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem warmRecordCount : warmRecs2.length = 520 := by decide +kernel

theorem warmCreditCount : (warmRecs2.filter (·.weighted)).length = 20 := by decide +kernel

theorem adaptiveRecordCount : adRecs2.length = 254 := by decide +kernel

theorem vertexRecordCount : vRecs2.length = 92 := by decide +kernel

theorem vertexProfileCount : (vRecs2.map (·.certs.length)).sum = 592 := by decide +kernel

theorem vertexProfilesWithJumps :
    (vRecs2.map (fun r => (r.certs.filter (fun c => !c.js.isEmpty)).length)).sum = 72 := by
  decide +kernel

theorem vertexPriceJumpCount : (vRecs2.map (fun r => (r.certs.map (·.js.length)).sum)).sum = 1204 := by
  decide +kernel

theorem warmBoxCount : (warmBoxes3 warmRecs2 adRecs2 vRecs2).length = 866 := by decide +kernel

end PoissonReserve.Paper1.SectionFour
