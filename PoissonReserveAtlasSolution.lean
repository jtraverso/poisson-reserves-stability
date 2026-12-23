module

public import PoissonReserve.Paper1.WarmMerge2.All

@[expose] public section

namespace PoissonReserve.Paper1

/-- The atlas gives the paper's reserve for both laws when 48 ≤ s. -/
theorem large_block_reserves.{u} :
    RescueReserve.{u} paper1Target {s | 48 ≤ s} ∧
    RedirectionReserve.{u} paper1Target {s | 48 ≤ s} := by
  have hg : 0 ≤ paper1Target := by unfold paper1Target; norm_num
  have hg₂ : paper1Target ≤ 1 / 2 := by unfold paper1Target; norm_num
  have h : AtlasObligation.{u} paper1Target :=
    atlas_of_support hg hg₂ (support_of_net (net_of_warm WarmMerge2.warm_obligation2))
  exact ⟨rescue_atlas_range hg hg₂ h, redirection_atlas_range hg hg₂ h⟩

end PoissonReserve.Paper1
