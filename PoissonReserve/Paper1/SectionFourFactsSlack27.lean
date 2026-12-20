module

public import PoissonReserve.Paper1.TwoSevenRescueScalars
public import PoissonReserve.Paper1.TwoSevenRepairScalars

@[expose] public section

/-!
# §4.6: slack of the `(s, d) = (2, 7)` inequalities

The degree-two four-edge condition `hAC` of `TwoSevenHyp` reads `X² ≤ Y Z` with
`X = 4(1-γ)p² - 2(s + d_ps)`, `Y = 4(1-γ)p² - 2 d_pp`, `Z = 4(1-γ)p² - 2 d_ss`, `γ = g_f/2`.
Its relative slack is `1 - X²/(Y Z)`.

* `rescue27_hAC_slack`: for the rescue law, `Y Z - X² ≥ (2/125) Y Z` for every `λ ∈ [0, 1]`;
* `rescue27_hAC_slack_one`: at `λ = 1` the relative slack is exactly
  `73482766669949401887500/4590685761255251014885113 ≈ 0.0160069`, below `0.017`;
* `repair27_hAC_slack`: for the redirection law, `Y Z - X² ≥ (3/100) Y Z` for every `h ∈ [0, 1]`.
  So the tightest `hAC` instance is the rescue one at `λ = 1`, relative slack `1.60%`.
* `rescue27_hAC_reserve_margin`: at `λ = 1`, `hAC` still holds with `γ` replaced by `237/5000`
  and fails with `19/400`: in terms of the reserve constant the margin is about `0.16%`.
* the majorant constants are tighter in their own terms: `s ≤ (77/50) p²` has relative slack
  `< 1/400` at `λ = 1` (`rescue27_sBound_tight`), the triple bound `127/50` has relative slack
  `< 1/500` at `λ = 0` (`rescue27_tri2_tight`), and `d_ss ≤ (127/100) p²` for redirection has
  relative slack `< 1/100` at `h = 1` (`repair27_dBound_tight`).
-/

noncomputable section
namespace PoissonReserve.Paper1.SectionFour
open PoissonReserve.Paper1

set_option maxHeartbeats 2000000

theorem rescue27_hAC_slack (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (2/125 : ℝ) * ((4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff true true (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711)) * (4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff false false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711))) ≤ (4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff true true (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711)) * (4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff false false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711)) - (4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * (rescuePairSame true false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711) + rescuePairDiff true false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711))) ^ 2 := by
  have hs : 0 ≤ 1 - t := by linarith
  have key : ((4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff true true (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711)) * (4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff false false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711)) - (4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * (rescuePairSame true false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711) + rescuePairDiff true false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711))) ^ 2) - (2/125 : ℝ) * ((4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff true true (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711)) * (4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff false false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711))) = (883281449230848031439/14177664900000000000000000) * t^0 * (1-t)^4 + (161221591948307254197923/840026645325000000000000000) * t^1 * (1-t)^3 + (39240958319442218532075929/199086314942025000000000000000) * t^2 * (1-t)^2 + (105010672978558492832807/1555361835484570312500000000) * t^3 * (1-t)^1 + (25833023015625840087281/796345259768100000000000000000) * t^4 * (1-t)^0 := by
    simp only [rescuePairSame, rescuePairDiff, γ27]; ring
  have hb : 0 ≤ (883281449230848031439/14177664900000000000000000) * t^0 * (1-t)^4 + (161221591948307254197923/840026645325000000000000000) * t^1 * (1-t)^3 + (39240958319442218532075929/199086314942025000000000000000) * t^2 * (1-t)^2 + (105010672978558492832807/1555361835484570312500000000) * t^3 * (1-t)^1 + (25833023015625840087281/796345259768100000000000000000) * t^4 * (1-t)^0 := by positivity
  linarith

theorem repair27_hAC_slack (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (3/100 : ℝ) * ((4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * repairPairDiff true true (13/15) (2/15) t) * (4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * repairPairDiff false false (13/15) (2/15) t)) ≤ (4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * repairPairDiff true true (13/15) (2/15) t) * (4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * repairPairDiff false false (13/15) (2/15) t) - (4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * (repairPairSame true false (13/15) (2/15) t + repairPairDiff true false (13/15) (2/15) t)) ^ 2 := by
  have hs : 0 ≤ 1 - t := by linarith
  have key : ((4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * repairPairDiff true true (13/15) (2/15) t) * (4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * repairPairDiff false false (13/15) (2/15) t) - (4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * (repairPairSame true false (13/15) (2/15) t + repairPairDiff true false (13/15) (2/15) t)) ^ 2) - (3/100 : ℝ) * ((4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * repairPairDiff true true (13/15) (2/15) t) * (4 * ((1 - γ27) * (9/56 + 79*t/1680) ^ 2) - 2 * repairPairDiff false false (13/15) (2/15) t)) = (94159481417969911/84015792000000000000) * t^0 * (1-t)^4 + (2805944425729624771/630118440000000000000) * t^1 * (1-t)^3 + (222913347713617903693/37807106400000000000000) * t^2 * (1-t)^2 + (1476223225425185975291/567106596000000000000000) * t^3 * (1-t)^1 + (46291894276521594317/22684263840000000000000000) * t^4 * (1-t)^0 := by
    simp only [repairPairSame, repairPairDiff, γ27]; ring
  have hb : 0 ≤ (94159481417969911/84015792000000000000) * t^0 * (1-t)^4 + (2805944425729624771/630118440000000000000) * t^1 * (1-t)^3 + (222913347713617903693/37807106400000000000000) * t^2 * (1-t)^2 + (1476223225425185975291/567106596000000000000000) * t^3 * (1-t)^1 + (46291894276521594317/22684263840000000000000000) * t^4 * (1-t)^0 := by positivity
  linarith

theorem rescue27_hAC_slack_one :
    (fun t : ℝ => 1 - (4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * (rescuePairSame true false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711) + rescuePairDiff true false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711))) ^ 2 / ((4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff true true (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711)) * (4 * ((1 - γ27) * (349/1680 + t/252) ^ 2) - 2 * rescuePairDiff false false (13/15) (2/15) (t * (1/5)) (1/3 + 20 * t / 711)))) 1 =
      73482766669949401887500 / 4590685761255251014885113 := by
  norm_num [rescuePairSame, rescuePairDiff, γ27]

theorem rescue27_hAC_slack_one_bounds :
    (2 / 125 : ℝ) < 73482766669949401887500 / 4590685761255251014885113 ∧
      (73482766669949401887500 / 4590685761255251014885113 : ℝ) < 17 / 1000 := by
  norm_num

theorem rescue27_hAC_reserve_margin :
    (4 * ((1 - (237/5000 : ℝ)) * (349/1680 + 1/252) ^ 2) - 2 * (rescuePairSame true false (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711) + rescuePairDiff true false (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711))) ^ 2 ≤ (4 * ((1 - (237/5000 : ℝ)) * (349/1680 + 1/252) ^ 2) - 2 * rescuePairDiff true true (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711)) * (4 * ((1 - (237/5000 : ℝ)) * (349/1680 + 1/252) ^ 2) - 2 * rescuePairDiff false false (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711)) ∧ 0 < (4 * ((1 - (237/5000 : ℝ)) * (349/1680 + 1/252) ^ 2) - 2 * rescuePairDiff true true (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711)) ∧
      (4 * ((1 - (19/400 : ℝ)) * (349/1680 + 1/252) ^ 2) - 2 * rescuePairDiff true true (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711)) * (4 * ((1 - (19/400 : ℝ)) * (349/1680 + 1/252) ^ 2) - 2 * rescuePairDiff false false (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711)) < (4 * ((1 - (19/400 : ℝ)) * (349/1680 + 1/252) ^ 2) - 2 * (rescuePairSame true false (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711) + rescuePairDiff true false (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711))) ^ 2 := by
  norm_num [rescuePairSame, rescuePairDiff]

theorem rescue27_sBound_tight :
    77 / 50 * (349/1680 + 1/252) ^ 2 - rescuePairSame true false (13/15) (2/15) (1 * (1/5)) (1/3 + 20 * 1 / 711) < 1 / 400 * (77 / 50 * (349/1680 + 1/252) ^ 2) := by
  norm_num [rescuePairSame]

theorem rescue27_tri2_tight :
    127 / 50 * (349/1680 + 0/252 : ℝ) ^ 3 - rescueTriple true false false (7/8) (1/8) (0 * (1/3)) (1/3 + 20 * 0 / 711) <
      1 / 500 * (127 / 50 * (349/1680 + 0/252 : ℝ) ^ 3) := by
  norm_num [rescueTriple]

theorem repair27_dBound_tight :
    127 / 100 * (9/56 + 79*1/1680 : ℝ) ^ 2 - repairPairDiff false false (13/15) (2/15) 1 <
      1 / 100 * (127 / 100 * (9/56 + 79*1/1680 : ℝ) ^ 2) := by
  norm_num [repairPairDiff]

end PoissonReserve.Paper1.SectionFour
