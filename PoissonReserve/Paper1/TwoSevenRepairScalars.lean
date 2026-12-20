module

public import PoissonReserve.Paper1.TwoSevenSupport
public import PoissonReserve.Paper1.TwoSevenRepairExact

/-!
# Scalar bounds for the repair gate averages at `(s, d) = (2, 7)`

Each inequality is a polynomial inequality in one variable on `[0, 1]`, proved by an explicit
nonnegative Bernstein expansion.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1

set_option maxHeartbeats 1000000

theorem repair27_PS_le (x y : Bool) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    repairPairSame x y (13/15) (2/15) h ≤ repairPairSame true false (13/15) (2/15) h := by
  have hs : 0 ≤ 1 - h := by linarith
  cases x <;> cases y
  · have key : (repairPairSame true false (13/15) (2/15) h) - (repairPairSame false false (13/15) (2/15) h) = (169/48600) * h^2 := by simp only [repairPairSame]; ring
    have hb : 0 ≤ (169/48600) * h^2 := by positivity
    linarith
  · have key : (repairPairSame true false (13/15) (2/15) h) - (repairPairSame false true (13/15) (2/15) h) = 0 := by simp only [repairPairSame]; ring
    linarith
  · have key : (repairPairSame true false (13/15) (2/15) h) - (repairPairSame true false (13/15) (2/15) h) = 0 := by simp only [repairPairSame]; ring
    linarith
  · have key : (repairPairSame true false (13/15) (2/15) h) - (repairPairSame true true (13/15) (2/15) h) = 0 := by simp only [repairPairSame]; ring
    linarith

theorem repair27_PD_le (x y : Bool) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    repairPairDiff x y (13/15) (2/15) h ≤ repairPairDiff false false (13/15) (2/15) h := by
  have hs : 0 ≤ 1 - h := by linarith
  cases x <;> cases y
  · have key : (repairPairDiff false false (13/15) (2/15) h) - (repairPairDiff false false (13/15) (2/15) h) = 0 := by simp only [repairPairDiff]; ring
    linarith
  · have key : (repairPairDiff false false (13/15) (2/15) h) - (repairPairDiff false true (13/15) (2/15) h) = (377/97200) * h^1 * (1-h)^1 + (91/16200) * h^2 := by simp only [repairPairDiff]; ring
    have hb : 0 ≤ (377/97200) * h^1 * (1-h)^1 + (91/16200) * h^2 := by positivity
    linarith
  · have key : (repairPairDiff false false (13/15) (2/15) h) - (repairPairDiff true false (13/15) (2/15) h) = (377/97200) * h^1 * (1-h)^1 + (91/16200) * h^2 := by simp only [repairPairDiff]; ring
    have hb : 0 ≤ (377/97200) * h^1 * (1-h)^1 + (91/16200) * h^2 := by positivity
    linarith
  · have key : (repairPairDiff false false (13/15) (2/15) h) - (repairPairDiff true true (13/15) (2/15) h) = (377/48600) * h^1 * (1-h)^1 + (3107/291600) * h^2 := by simp only [repairPairDiff]; ring
    have hb : 0 ≤ (377/48600) * h^1 * (1-h)^1 + (3107/291600) * h^2 := by positivity
    linarith

theorem repair27_PD_mid (y : Bool) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    repairPairDiff true y (13/15) (2/15) h ≤ repairPairDiff true false (13/15) (2/15) h := by
  have hs : 0 ≤ 1 - h := by linarith
  cases y
  · have key : (repairPairDiff true false (13/15) (2/15) h) - (repairPairDiff true false (13/15) (2/15) h) = 0 := by simp only [repairPairDiff]; ring
    linarith
  · have key : (repairPairDiff true false (13/15) (2/15) h) - (repairPairDiff true true (13/15) (2/15) h) = (377/97200) * h^1 * (1-h)^1 + (1469/291600) * h^2 := by simp only [repairPairDiff]; ring
    have hb : 0 ≤ (377/97200) * h^1 * (1-h)^1 + (1469/291600) * h^2 := by positivity
    linarith

theorem repair27_s0 (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ repairPairSame true false (13/15) (2/15) h := by
  have hs : 0 ≤ 1 - h := by linarith
  have key : (repairPairSame true false (13/15) (2/15) h) - (0) = (211/5400) * (1-h)^2 + (1643/16200) * h^1 * (1-h)^1 + (3199/48600) * h^2 := by simp only [repairPairSame, repairPairDiff, γ27]; ring
  have hb : 0 ≤ (211/5400) * (1-h)^2 + (1643/16200) * h^1 * (1-h)^1 + (3199/48600) * h^2 := by positivity
  linarith

theorem repair27_sBound (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    repairPairSame true false (13/15) (2/15) h ≤ 77 / 50 * (9/56 + 79*h/1680) ^ 2 := by
  have hs : 0 ≤ 1 - h := by linarith
  have key : (77 / 50 * (9/56 + 79*h/1680) ^ 2) - (repairPairSame true false (13/15) (2/15) h) = (17/24192) * (1-h)^2 + (12797/9072000) * h^1 * (1-h)^1 + (346097/544320000) * h^2 := by simp only [repairPairSame, repairPairDiff, γ27]; ring
  have hb : 0 ≤ (17/24192) * (1-h)^2 + (12797/9072000) * h^1 * (1-h)^1 + (346097/544320000) * h^2 := by positivity
  linarith

theorem repair27_dBound (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    repairPairDiff false false (13/15) (2/15) h ≤ 127 / 100 * (9/56 + 79*h/1680) ^ 2 := by
  have hs : 0 ≤ 1 - h := by linarith
  have key : (127 / 100 * (9/56 + 79*h/1680) ^ 2) - (repairPairDiff false false (13/15) (2/15) h) = (173903/25401600) * (1-h)^2 + (407123/42336000) * h^1 * (1-h)^1 + (34109/94080000) * h^2 := by simp only [repairPairSame, repairPairDiff, γ27]; ring
  have hb : 0 ≤ (173903/25401600) * (1-h)^2 + (407123/42336000) * h^1 * (1-h)^1 + (34109/94080000) * h^2 := by positivity
  linarith

theorem repair27_dpp0 (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ repairPairDiff true true (13/15) (2/15) h := by
  have hs : 0 ≤ 1 - h := by linarith
  have key : (repairPairDiff true true (13/15) (2/15) h) - (0) = (841/32400) * (1-h)^2 + (3277/48600) * h^1 * (1-h)^1 + (12769/291600) * h^2 := by simp only [repairPairSame, repairPairDiff, γ27]; ring
  have hb : 0 ≤ (841/32400) * (1-h)^2 + (3277/48600) * h^1 * (1-h)^1 + (12769/291600) * h^2 := by positivity
  linarith

theorem repair27_dss0 (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ repairPairDiff false false (13/15) (2/15) h := by
  have hs : 0 ≤ 1 - h := by linarith
  have key : (repairPairDiff false false (13/15) (2/15) h) - (0) = (841/32400) * (1-h)^2 + (203/2700) * h^1 * (1-h)^1 + (49/900) * h^2 := by simp only [repairPairSame, repairPairDiff, γ27]; ring
  have hb : 0 ≤ (841/32400) * (1-h)^2 + (203/2700) * h^1 * (1-h)^1 + (49/900) * h^2 := by positivity
  linarith

theorem repair27_hY (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (repairPairSame true false (13/15) (2/15) h - repairPairDiff true false (13/15) (2/15) h) ^ 2 ≤ repairPairDiff true true (13/15) (2/15) h * repairPairDiff false false (13/15) (2/15) h := by
  have hs : 0 ≤ 1 - h := by linarith
  have key : (repairPairDiff true true (13/15) (2/15) h * repairPairDiff false false (13/15) (2/15) h) - ((repairPairSame true false (13/15) (2/15) h - repairPairDiff true false (13/15) (2/15) h) ^ 2) = (2743/5467500) * (1-h)^4 + (127361/43740000) * h^1 * (1-h)^3 + (1644643/262440000) * h^2 * (1-h)^2 + (14029561/2361960000) * h^3 * (1-h)^1 + (4948853/2361960000) * h^4 := by simp only [repairPairSame, repairPairDiff, γ27]; ring
  have hb : 0 ≤ (2743/5467500) * (1-h)^4 + (127361/43740000) * h^1 * (1-h)^3 + (1644643/262440000) * h^2 * (1-h)^2 + (14029561/2361960000) * h^3 * (1-h)^1 + (4948853/2361960000) * h^4 := by positivity
  linarith

theorem repair27_hA (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (1/50 : ℝ) ≤ 4 * ((1 - γ27) * (9/56 + 79*h/1680) ^ 2) - 2 * repairPairDiff true true (13/15) (2/15) h := by
  have hs : 0 ≤ 1 - h := by linarith
  have key : (4 * ((1 - γ27) * (9/56 + 79*h/1680) ^ 2) - 2 * repairPairDiff true true (13/15) (2/15) h) - ((1/50 : ℝ)) = (42329533/1587600000) * (1-h)^2 + (1904684113/23814000000) * h^1 * (1-h)^1 + (81617859493/1428840000000) * h^2 := by simp only [repairPairSame, repairPairDiff, γ27]; ring
  have hb : 0 ≤ (42329533/1587600000) * (1-h)^2 + (1904684113/23814000000) * h^1 * (1-h)^1 + (81617859493/1428840000000) * h^2 := by positivity
  linarith

theorem repair27_hAC (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (4 * ((1 - γ27) * (9/56 + 79*h/1680) ^ 2) - 2 * (repairPairSame true false (13/15) (2/15) h + repairPairDiff true false (13/15) (2/15) h)) ^ 2 ≤ (4 * ((1 - γ27) * (9/56 + 79*h/1680) ^ 2) - 2 * repairPairDiff true true (13/15) (2/15) h) * (4 * ((1 - γ27) * (9/56 + 79*h/1680) ^ 2) - 2 * repairPairDiff false false (13/15) (2/15) h) := by
  have hs : 0 ≤ 1 - h := by linarith
  have key : ((4 * ((1 - γ27) * (9/56 + 79*h/1680) ^ 2) - 2 * repairPairDiff true true (13/15) (2/15) h) * (4 * ((1 - γ27) * (9/56 + 79*h/1680) ^ 2) - 2 * repairPairDiff false false (13/15) (2/15) h)) - ((4 * ((1 - γ27) * (9/56 + 79*h/1680) ^ 2) - 2 * (repairPairSame true false (13/15) (2/15) h + repairPairDiff true false (13/15) (2/15) h)) ^ 2) = (2542029463/2143260000000) * (1-h)^4 + (1216362313/255150000000) * h^1 * (1-h)^3 + (519058908497/80372250000000) * h^2 * (1-h)^2 + (4406174659561/1446700500000000) * h^3 * (1-h)^1 + (3036212773663/23147208000000000) * h^4 := by simp only [repairPairSame, repairPairDiff, γ27]; ring
  have hb : 0 ≤ (2542029463/2143260000000) * (1-h)^4 + (1216362313/255150000000) * h^1 * (1-h)^3 + (519058908497/80372250000000) * h^2 * (1-h)^2 + (4406174659561/1446700500000000) * h^3 * (1-h)^1 + (3036212773663/23147208000000000) * h^4 := by positivity
  linarith

theorem repair27_tri (x y z : Bool) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    repairTriple x y z (7/8) (1/8) h ≤ 27 / 10 * (9/56 + 79*h/1680) ^ 3 := by
  have hs : 0 ≤ 1 - h := by linarith
  cases x <;> cases y <;> cases z
  · have key : (27 / 10 * (9/56 + 79*h/1680) ^ 3) - (repairTriple false false false (7/8) (1/8) h) = (9862051/2023096320) * (1-h)^3 + (8243743/632217600) * h^1 * (1-h)^2 + (464426603/50577408000) * h^2 * (1-h)^1 + (164194903/126443520000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9862051/2023096320) * (1-h)^3 + (8243743/632217600) * h^1 * (1-h)^2 + (464426603/50577408000) * h^2 * (1-h)^1 + (164194903/126443520000) * h^3 := by positivity
    linarith
  · have key : (27 / 10 * (9/56 + 79*h/1680) ^ 3) - (repairTriple false false true (7/8) (1/8) h) = (9862051/2023096320) * (1-h)^3 + (63928483/3793305600) * h^1 * (1-h)^2 + (1023859603/50577408000) * h^2 * (1-h)^1 + (3241729709/379330560000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9862051/2023096320) * (1-h)^3 + (63928483/3793305600) * h^1 * (1-h)^2 + (1023859603/50577408000) * h^2 * (1-h)^1 + (3241729709/379330560000) * h^3 := by positivity
    linarith
  · have key : (27 / 10 * (9/56 + 79*h/1680) ^ 3) - (repairTriple false true false (7/8) (1/8) h) = (9862051/2023096320) * (1-h)^3 + (849083353/60692889600) * h^1 * (1-h)^2 + (840849967/75866112000) * h^2 * (1-h)^1 + (82812943/56197120000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9862051/2023096320) * (1-h)^3 + (849083353/60692889600) * h^1 * (1-h)^2 + (840849967/75866112000) * h^2 * (1-h)^1 + (82812943/56197120000) * h^3 := by positivity
    linarith
  · have key : (27 / 10 * (9/56 + 79*h/1680) ^ 3) - (repairTriple false true true (7/8) (1/8) h) = (9862051/2023096320) * (1-h)^3 + (1080539753/60692889600) * h^1 * (1-h)^2 + (4909744151/227598336000) * h^2 * (1-h)^1 + (1460943829/168591360000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9862051/2023096320) * (1-h)^3 + (1080539753/60692889600) * h^1 * (1-h)^2 + (4909744151/227598336000) * h^2 * (1-h)^1 + (1460943829/168591360000) * h^3 := by positivity
    linarith
  · have key : (27 / 10 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true false false (7/8) (1/8) h) = (9862051/2023096320) * (1-h)^3 + (849083353/60692889600) * h^1 * (1-h)^2 + (840849967/75866112000) * h^2 * (1-h)^1 + (82812943/56197120000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9862051/2023096320) * (1-h)^3 + (849083353/60692889600) * h^1 * (1-h)^2 + (840849967/75866112000) * h^2 * (1-h)^1 + (82812943/56197120000) * h^3 := by positivity
    linarith
  · have key : (27 / 10 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true false true (7/8) (1/8) h) = (9862051/2023096320) * (1-h)^3 + (1080539753/60692889600) * h^1 * (1-h)^2 + (4909744151/227598336000) * h^2 * (1-h)^1 + (1460943829/168591360000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9862051/2023096320) * (1-h)^3 + (1080539753/60692889600) * h^1 * (1-h)^2 + (4909744151/227598336000) * h^2 * (1-h)^1 + (1460943829/168591360000) * h^3 := by positivity
    linarith
  · have key : (27 / 10 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true true false (7/8) (1/8) h) = (9862051/2023096320) * (1-h)^3 + (453383689/30346444800) * h^1 * (1-h)^2 + (6431377177/455196672000) * h^2 * (1-h)^1 + (8710405129/2275983360000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9862051/2023096320) * (1-h)^3 + (453383689/30346444800) * h^1 * (1-h)^2 + (6431377177/455196672000) * h^2 * (1-h)^1 + (8710405129/2275983360000) * h^3 := by positivity
    linarith
  · have key : (27 / 10 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true true true (7/8) (1/8) h) = (9862051/2023096320) * (1-h)^3 + (189703963/10115481600) * h^1 * (1-h)^2 + (3648419059/151732224000) * h^2 * (1-h)^1 + (70153550387/6827950080000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9862051/2023096320) * (1-h)^3 + (189703963/10115481600) * h^1 * (1-h)^2 + (3648419059/151732224000) * h^2 * (1-h)^1 + (70153550387/6827950080000) * h^3 := by positivity
    linarith

theorem repair27_tri1 (y : Bool) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    repairTriple true y true (7/8) (1/8) h ≤ 44 / 25 * (9/56 + 79*h/1680) ^ 3 := by
  have hs : 0 ≤ 1 - h := by linarith
  cases y
  · have key : (44 / 25 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true false true (7/8) (1/8) h) = (9839279/10115481600) * (1-h)^3 + (810908557/303464448000) * h^1 * (1-h)^2 + (2291293219/1137991680000) * h^2 * (1-h)^1 + (1809614609/7586611200000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9839279/10115481600) * (1-h)^3 + (810908557/303464448000) * h^1 * (1-h)^2 + (2291293219/1137991680000) * h^2 * (1-h)^1 + (1809614609/7586611200000) * h^3 := by positivity
    linarith
  · have key : (44 / 25 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true true true (7/8) (1/8) h) = (9839279/10115481600) * (1-h)^3 + (183221447/50577408000) * h^1 * (1-h)^2 + (3403810271/758661120000) * h^2 * (1-h)^1 + (63069892303/34139750400000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (9839279/10115481600) * (1-h)^3 + (183221447/50577408000) * h^1 * (1-h)^2 + (3403810271/758661120000) * h^2 * (1-h)^1 + (63069892303/34139750400000) * h^3 := by positivity
    linarith

theorem repair27_tri2 (y z : Bool) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    repairTriple true y z (7/8) (1/8) h ≤ 127 / 50 * (9/56 + 79*h/1680) ^ 3 := by
  have hs : 0 ≤ 1 - h := by linarith
  cases y <;> cases z
  · have key : (127 / 50 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true false false (7/8) (1/8) h) = (42591791/10115481600) * (1-h)^3 + (3463835453/303464448000) * h^1 * (1-h)^2 + (2941417067/379330560000) * h^2 * (1-h)^1 + (297558761/7586611200000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (42591791/10115481600) * (1-h)^3 + (3463835453/303464448000) * h^1 * (1-h)^2 + (2941417067/379330560000) * h^2 * (1-h)^1 + (297558761/7586611200000) * h^3 := by positivity
    linarith
  · have key : (127 / 50 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true false true (7/8) (1/8) h) = (42591791/10115481600) * (1-h)^3 + (4621117453/303464448000) * h^1 * (1-h)^2 + (20760222451/1137991680000) * h^2 * (1-h)^1 + (54860283761/7586611200000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (42591791/10115481600) * (1-h)^3 + (4621117453/303464448000) * h^1 * (1-h)^2 + (20760222451/1137991680000) * h^2 * (1-h)^1 + (54860283761/7586611200000) * h^3 := by positivity
    linarith
  · have key : (127 / 50 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true true false (7/8) (1/8) h) = (42591791/10115481600) * (1-h)^3 + (1876127789/151732224000) * h^1 * (1-h)^2 + (24579889277/2275983360000) * h^2 * (1-h)^1 + (27228742829/11379916800000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (42591791/10115481600) * (1-h)^3 + (1876127789/151732224000) * h^1 * (1-h)^2 + (24579889277/2275983360000) * h^2 * (1-h)^1 + (27228742829/11379916800000) * h^3 := by positivity
    linarith
  · have key : (127 / 50 * (9/56 + 79*h/1680) ^ 3) - (repairTriple true true true (7/8) (1/8) h) = (42591791/10115481600) * (1-h)^3 + (818256263/50577408000) * h^1 * (1-h)^2 + (15716429759/758661120000) * h^2 * (1-h)^1 + (301797903487/34139750400000) * h^3 := by simp only [repairTriple]; ring
    have hb : 0 ≤ (42591791/10115481600) * (1-h)^3 + (818256263/50577408000) * h^1 * (1-h)^2 + (15716429759/758661120000) * h^2 * (1-h)^1 + (301797903487/34139750400000) * h^3 := by positivity
    linarith

theorem repair27_quad (x y : Bool) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    repairQuad x y (15/17) (2/17) h ≤ 26 / 5 * (9/56 + 79*h/1680) ^ 4 := by
  have hs : 0 ≤ 1 - h := by linarith
  cases x <;> cases y
  · have key : (26 / 5 * (9/56 + 79*h/1680) ^ 4) - (repairQuad false false (15/17) (2/17) h) = (3942527693/2053467351040) * (1-h)^4 + (41041653211/5133668377600) * h^1 * (1-h)^3 + (1142888035671/102673367552000) * h^2 * (1-h)^2 + (8127404693377/1540100513280000) * h^3 * (1-h)^1 + (214669046308573/1663308554342400000) * h^4 := by simp only [repairQuad]; ring
    have hb : 0 ≤ (3942527693/2053467351040) * (1-h)^4 + (41041653211/5133668377600) * h^1 * (1-h)^3 + (1142888035671/102673367552000) * h^2 * (1-h)^2 + (8127404693377/1540100513280000) * h^3 * (1-h)^1 + (214669046308573/1663308554342400000) * h^4 := by positivity
    linarith
  · have key : (26 / 5 * (9/56 + 79*h/1680) ^ 4) - (repairQuad false true (15/17) (2/17) h) = (3942527693/2053467351040) * (1-h)^4 + (45848455211/5133668377600) * h^1 * (1-h)^3 + (4729910067013/308020102656000) * h^2 * (1-h)^2 + (5912709164459/513366837760000) * h^3 * (1-h)^1 + (5254579334308573/1663308554342400000) * h^4 := by simp only [repairQuad]; ring
    have hb : 0 ≤ (3942527693/2053467351040) * (1-h)^4 + (45848455211/5133668377600) * h^1 * (1-h)^3 + (4729910067013/308020102656000) * h^2 * (1-h)^2 + (5912709164459/513366837760000) * h^3 * (1-h)^1 + (5254579334308573/1663308554342400000) * h^4 := by positivity
    linarith
  · have key : (26 / 5 * (9/56 + 79*h/1680) ^ 4) - (repairQuad true false (15/17) (2/17) h) = (3942527693/2053467351040) * (1-h)^4 + (45848455211/5133668377600) * h^1 * (1-h)^3 + (4729910067013/308020102656000) * h^2 * (1-h)^2 + (5912709164459/513366837760000) * h^3 * (1-h)^1 + (5254579334308573/1663308554342400000) * h^4 := by simp only [repairQuad]; ring
    have hb : 0 ≤ (3942527693/2053467351040) * (1-h)^4 + (45848455211/5133668377600) * h^1 * (1-h)^3 + (4729910067013/308020102656000) * h^2 * (1-h)^2 + (5912709164459/513366837760000) * h^3 * (1-h)^1 + (5254579334308573/1663308554342400000) * h^4 := by positivity
    linarith
  · have key : (26 / 5 * (9/56 + 79*h/1680) ^ 4) - (repairQuad true true (15/17) (2/17) h) = (3942527693/2053467351040) * (1-h)^4 + (50655257211/5133668377600) * h^1 * (1-h)^3 + (344520201589/18118829568000) * h^2 * (1-h)^2 + (25077504293377/1540100513280000) * h^3 * (1-h)^1 + (8696287982308573/1663308554342400000) * h^4 := by simp only [repairQuad]; ring
    have hb : 0 ≤ (3942527693/2053467351040) * (1-h)^4 + (50655257211/5133668377600) * h^1 * (1-h)^3 + (344520201589/18118829568000) * h^2 * (1-h)^2 + (25077504293377/1540100513280000) * h^3 * (1-h)^1 + (8696287982308573/1663308554342400000) * h^4 := by positivity
    linarith

end PoissonReserve.Paper1
