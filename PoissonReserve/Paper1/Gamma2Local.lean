module

public import PoissonReserve.Core

/-!
# γ₂(V) = 58/(553 s): local inequalities (R028 §3, nonnegative form)

The potential `Hp = max(0, J, K, G)` of R028 §3 (`μ = 1/2`, `c = 1/8`, `D₀ = 553/58`), with
`J = 4(1+z/8)² - D₀`, `K = U(J,J) - D₀`, `G = 13z²/100 + 8z/5 - 13`.
Each lemma is one local (block or reverse-pair cluster) inequality, proved by explicit
completion of squares (certificates generated and checked with exact rational arithmetic).
-/

@[expose] public section


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section
namespace PoissonReserve.Paper1.Gamma2

def Jq (z : ℝ) : ℝ := z^2/16 + z - 321/58
def Kq (z : ℝ) : ℝ := z^2/14 + 12*z/7 - 4189/406
def Gq (z : ℝ) : ℝ := 13*z^2/100 + 8*z/5 - 13

/-- The R028 potential `H = max(0, J, K, G)`. -/
def Hp (z : ℝ) : ℝ := max (max 0 (Jq z)) (max (Kq z) (Gq z))

theorem hZ (z : ℝ) : (0:ℝ) ≤ Hp z := le_trans (le_max_left 0 (Jq z)) (le_max_left _ _)
theorem hJ (z : ℝ) : Jq z ≤ Hp z := le_trans (le_max_right 0 (Jq z)) (le_max_left _ _)
theorem hK (z : ℝ) : Kq z ≤ Hp z := le_trans (le_max_left (Kq z) (Gq z)) (le_max_right _ _)
theorem hG (z : ℝ) : Gq z ≤ Hp z := le_trans (le_max_right (Kq z) (Gq z)) (le_max_right _ _)

theorem Hp_nonneg (z : ℝ) : 0 ≤ Hp z := hZ z

theorem Hp_zero : Hp 0 = 0 := by
  unfold Hp Jq Kq Gq; norm_num

theorem Hp_cases (z : ℝ) : Hp z = 0 ∨ Hp z = Jq z ∨ Hp z = Kq z ∨ Hp z = Gq z := by
  unfold Hp
  rcases max_choice (max 0 (Jq z)) (max (Kq z) (Gq z)) with h | h <;> rw [h]
  · rcases max_choice 0 (Jq z) with h' | h' <;> rw [h'] <;> simp
  · rcases max_choice (Kq z) (Gq z) with h' | h' <;> rw [h'] <;> simp

theorem Hp_ge_ell (z : ℝ) (hz : 0 ≤ z) : (z^2 - 25)/9 ≤ Hp z := by
  rcases le_total z 5 with h1 | h1
  · have := hZ z; nlinarith
  · rcases le_total z 10 with h2 | h2
    · have := hJ z; simp only [Jq] at this
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    · have := hG z; simp only [Gq] at this
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2)]

theorem l21_ZZ (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    0 + 0 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  have hT := hJ z
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-1:ℝ)/2)*y2 + ((-1:ℝ)/8)*z + ((-1):ℝ)), sq_nonneg ((1:ℝ)*y2 + ((-1:ℝ)/4)*z + ((-2):ℝ)), hz, hT]

theorem l21_ZJ (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    0 + Jq y2 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  rcases le_total z (7:ℝ) with hu | hl
  · have hu : 0 ≤ (7:ℝ) - z := by linarith
    have hT := hJ z
    try simp only [Jq, Kq, Gq] at *
    nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-1:ℝ)/2)*y2 + ((-1:ℝ)/8)*z + ((-1):ℝ)), sq_nonneg ((1:ℝ)*y2 + ((-3:ℝ)/11)*z + ((-32:ℝ)/11)), hz, hu, mul_nonneg (hz) hu, hT]
  · have hl : 0 ≤ z - (7:ℝ) := by linarith
    have hT := hG z
    try simp only [Jq, Kq, Gq] at *
    nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-1:ℝ)/2)*y2 + ((-1:ℝ)/8)*z + ((-1):ℝ)), sq_nonneg ((1:ℝ)*y2 + ((-3:ℝ)/11)*z + ((-32:ℝ)/11)), sq_nonneg (z - (7:ℝ)), hl, hT]

theorem l21_ZK (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    0 + Kq y2 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  have hT := hK z
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-1:ℝ)/2)*y2 + ((-1:ℝ)/8)*z + ((-1):ℝ)), sq_nonneg ((1:ℝ)*y2 + ((-21:ℝ)/76)*z + ((-66:ℝ)/19)), sq_nonneg (z - (0:ℝ)), hz, hT]

theorem l21_ZG (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    0 + Gq y2 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  rcases le_total z (1:ℝ) with hu | hl
  · have hu : 0 ≤ (1:ℝ) - z := by linarith
    have hT := hK z
    try simp only [Jq, Kq, Gq] at *
    nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-1:ℝ)/2)*y2 + ((-1:ℝ)/8)*z + ((-1):ℝ)), sq_nonneg ((1:ℝ)*y2 + ((-75:ℝ)/248)*z + ((-115:ℝ)/31)), hz, hu, mul_nonneg (hz) hu, hT]
  · have hl : 0 ≤ z - (1:ℝ) := by linarith
    have hT := hG z
    try simp only [Jq, Kq, Gq] at *
    nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-1:ℝ)/2)*y2 + ((-1:ℝ)/8)*z + ((-1):ℝ)), sq_nonneg ((1:ℝ)*y2 + ((-75:ℝ)/248)*z + ((-115:ℝ)/31)), sq_nonneg (z - (1:ℝ)), hl, hT]

theorem l21_JJ (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    Jq y1 + Jq y2 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  have hT := hK z
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-8:ℝ)/15)*y2 + ((-2:ℝ)/15)*z + ((-8:ℝ)/5)), sq_nonneg ((1:ℝ)*y2 + ((-2:ℝ)/7)*z + ((-24:ℝ)/7)), hz, hT]

theorem l21_JK (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    Jq y1 + Kq y2 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  rcases le_total z (8:ℝ) with hu | hl
  · have hu : 0 ≤ (8:ℝ) - z := by linarith
    have hT := hK z
    try simp only [Jq, Kq, Gq] at *
    nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-8:ℝ)/15)*y2 + ((-2:ℝ)/15)*z + ((-8:ℝ)/5)), sq_nonneg ((1:ℝ)*y2 + ((-161:ℝ)/556)*z + ((-558:ℝ)/139)), hz, hu, mul_nonneg (hz) hu, hT]
  · have hl : 0 ≤ z - (8:ℝ) := by linarith
    have hT := hG z
    try simp only [Jq, Kq, Gq] at *
    nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-8:ℝ)/15)*y2 + ((-2:ℝ)/15)*z + ((-8:ℝ)/5)), sq_nonneg ((1:ℝ)*y2 + ((-161:ℝ)/556)*z + ((-558:ℝ)/139)), sq_nonneg (z - (8:ℝ)), hl, hT]

theorem l21_JG (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    Jq y1 + Gq y2 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  have hT := hG z
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-8:ℝ)/15)*y2 + ((-2:ℝ)/15)*z + ((-8:ℝ)/5)), sq_nonneg ((1:ℝ)*y2 + ((-115:ℝ)/362)*z + ((-780:ℝ)/181)), sq_nonneg (z - ((16360:ℝ)/3797)), hT]

theorem l21_KK (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    Kq y1 + Kq y2 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  rcases le_total z ((15:ℝ)/2) with hu | hl
  · have hu : 0 ≤ ((15:ℝ)/2) - z := by linarith
    have hT := hK z
    try simp only [Jq, Kq, Gq] at *
    nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-7:ℝ)/13)*y2 + ((-7:ℝ)/52)*z + ((-2):ℝ)), sq_nonneg ((1:ℝ)*y2 + ((-7:ℝ)/24)*z + ((-13:ℝ)/3)), hz, hu, mul_nonneg (hz) hu, hT]
  · have hl : 0 ≤ z - ((15:ℝ)/2) := by linarith
    have hT := hG z
    try simp only [Jq, Kq, Gq] at *
    nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-7:ℝ)/13)*y2 + ((-7:ℝ)/52)*z + ((-2):ℝ)), sq_nonneg ((1:ℝ)*y2 + ((-7:ℝ)/24)*z + ((-13:ℝ)/3)), sq_nonneg (z - ((15:ℝ)/2)), hl, hT]

theorem l21_KG (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    Kq y1 + Gq y2 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  have hT := hG z
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-7:ℝ)/13)*y2 + ((-7:ℝ)/52)*z + ((-2):ℝ)), sq_nonneg ((1:ℝ)*y2 + ((-250:ℝ)/781)*z + ((-3640:ℝ)/781)), sq_nonneg (z - ((216360:ℝ)/32249)), hT]

theorem l21_GG (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    Gq y1 + Gq y2 + 2*y1 + 2*y2 - y1^2 - y2^2 + y1*y2 + (y1+y2)*z/4 ≤ 553/58 + Hp z := by
  have hT := hG z
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y1 + ((-50:ℝ)/87)*y2 + ((-25:ℝ)/174)*z + ((-60:ℝ)/29)), sq_nonneg ((1:ℝ)*y2 + ((-25:ℝ)/74)*z + ((-180:ℝ)/37)), sq_nonneg (z - ((3080:ℝ)/337)), hT]

theorem l12_Z (y z1 z2 : ℝ) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    0 + 2*y - y^2 + y*(z1+z2)/4 ≤ 553/58 + Hp z1 + Hp z2 := by
  have e1 := Hp_ge_ell z1 hz1
  have e2 := Hp_ge_ell z2 hz2
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y + ((-1:ℝ)/8)*z1 + ((-1:ℝ)/8)*z2 + ((-1):ℝ)), sq_nonneg ((1:ℝ)*z1 + ((-9:ℝ)/55)*z2 + ((-72:ℝ)/55)), sq_nonneg ((1:ℝ)*z2 + ((-36:ℝ)/23)), e1, e2]

theorem l12_J (y z1 z2 : ℝ) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    Jq y + 2*y - y^2 + y*(z1+z2)/4 ≤ 553/58 + Hp z1 + Hp z2 := by
  have e1 := Hp_ge_ell z1 hz1
  have e2 := Hp_ge_ell z2 hz2
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y + ((-2:ℝ)/15)*z1 + ((-2:ℝ)/15)*z2 + ((-8:ℝ)/5)), sq_nonneg ((1:ℝ)*z1 + ((-3:ℝ)/17)*z2 + ((-36:ℝ)/17)), sq_nonneg ((1:ℝ)*z2 + ((-18:ℝ)/7)), e1, e2]

theorem l12_K (y z1 z2 : ℝ) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    Kq y + 2*y - y^2 + y*(z1+z2)/4 ≤ 553/58 + Hp z1 + Hp z2 := by
  have e1 := Hp_ge_ell z1 hz1
  have e2 := Hp_ge_ell z2 hz2
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y + ((-7:ℝ)/52)*z1 + ((-7:ℝ)/52)*z2 + ((-2):ℝ)), sq_nonneg ((1:ℝ)*z1 + ((-63:ℝ)/353)*z2 + ((-936:ℝ)/353)), sq_nonneg ((1:ℝ)*z2 + ((-468:ℝ)/145)), e1, e2]

theorem l12_G (y z1 z2 : ℝ) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    Gq y + 2*y - y^2 + y*(z1+z2)/4 ≤ 553/58 + Hp z1 + Hp z2 := by
  have e1 := Hp_ge_ell z1 hz1
  have e2 := Hp_ge_ell z2 hz2
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*y + ((-25:ℝ)/174)*z1 + ((-25:ℝ)/174)*z2 + ((-60:ℝ)/29)), sq_nonneg ((1:ℝ)*z1 + ((-75:ℝ)/389)*z2 + ((-1080:ℝ)/389)), sq_nonneg ((1:ℝ)*z2 + ((-540:ℝ)/157)), e1, e2]

-- min value 544/319
theorem cSS_ZZ (p r ya yb : ℝ) :
    0 + 0 + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-89:ℝ)/287)*yb + ((-783:ℝ)/287)), sq_nonneg ((1:ℝ)*yb + ((-87:ℝ)/22))]

-- min value 189841/146682
theorem cSS_ZJ (p r ya yb : ℝ) :
    0 + Jq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-89:ℝ)/287)*yb + ((-783:ℝ)/287)), sq_nonneg ((1:ℝ)*yb + ((-13432:ℝ)/2529))]

-- min value 218419/126266
theorem cSS_ZK (p r ya yb : ℝ) :
    0 + Kq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-89:ℝ)/287)*yb + ((-783:ℝ)/287)), sq_nonneg ((1:ℝ)*yb + ((-1884:ℝ)/311))]

-- min value 1114745/402201
theorem cSS_ZG (p r ya yb : ℝ) :
    0 + Gq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-89:ℝ)/287)*yb + ((-783:ℝ)/287)), sq_nonneg ((1:ℝ)*yb + ((-92560:ℝ)/13869))]

-- min value 189841/146682
theorem cSS_JZ (p r ya yb : ℝ) :
    Jq ya + 0 + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-1424:ℝ)/4169)*yb + ((-15912:ℝ)/4169)), sq_nonneg ((1:ℝ)*yb + ((-11065:ℝ)/2529))]

-- min value 1394/8845
theorem cSS_JJ (p r ya yb : ℝ) :
    Jq ya + Jq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-1424:ℝ)/4169)*yb + ((-15912:ℝ)/4169)), sq_nonneg ((1:ℝ)*yb + ((-1768:ℝ)/305))]

-- min value 170225/905873
theorem cSS_JK (p r ya yb : ℝ) :
    Jq ya + Kq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-1424:ℝ)/4169)*yb + ((-15912:ℝ)/4169)), sq_nonneg ((1:ℝ)*yb + ((-204938:ℝ)/31237))]

-- min value 10076571/11524774
theorem cSS_JG (p r ya yb : ℝ) :
    Jq ya + Gq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-1424:ℝ)/4169)*yb + ((-15912:ℝ)/4169)), sq_nonneg ((1:ℝ)*yb + ((-1440020:ℝ)/198703))]

-- min value 218419/126266
theorem cSS_KZ (p r ya yb : ℝ) :
    Kq ya + 0 + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-1246:ℝ)/3595)*yb + ((-16038:ℝ)/3595)), sq_nonneg ((1:ℝ)*yb + ((-10029:ℝ)/2177))]

-- min value 170225/905873
theorem cSS_KJ (p r ya yb : ℝ) :
    Kq ya + Jq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-1246:ℝ)/3595)*yb + ((-16038:ℝ)/3595)), sq_nonneg ((1:ℝ)*yb + ((-189224:ℝ)/31237))]

-- min value 0
theorem cSS_KK (p r ya yb : ℝ) :
    Kq ya + Kq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-1246:ℝ)/3595)*yb + ((-16038:ℝ)/3595)), sq_nonneg ((1:ℝ)*yb + ((-198:ℝ)/29))]

-- min value 4810823/9915970
theorem cSS_KG (p r ya yb : ℝ) :
    Kq ya + Gq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-1246:ℝ)/3595)*yb + ((-16038:ℝ)/3595)), sq_nonneg ((1:ℝ)*yb + ((-258100:ℝ)/34193))]

-- min value 1114745/402201
theorem cSS_GZ (p r ya yb : ℝ) :
    Gq ya + 0 + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-8900:ℝ)/23201)*yb + ((-112140:ℝ)/23201)), sq_nonneg ((1:ℝ)*yb + ((-66541:ℝ)/13869))]

-- min value 10076571/11524774
theorem cSS_GJ (p r ya yb : ℝ) :
    Gq ya + Jq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-8900:ℝ)/23201)*yb + ((-112140:ℝ)/23201)), sq_nonneg ((1:ℝ)*yb + ((-1250264:ℝ)/198703))]

-- min value 4810823/9915970
theorem cSS_GK (p r ya yb : ℝ) :
    Gq ya + Kq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-8900:ℝ)/23201)*yb + ((-112140:ℝ)/23201)), sq_nonneg ((1:ℝ)*yb + ((-1209986:ℝ)/170965))]

-- min value 5065/6583
theorem cSS_GG (p r ya yb : ℝ) :
    Gq ya + Gq yb + 2*(p+r+ya+yb) - p^2 - r^2 - ya^2 - yb^2 + p*ya + r*yb
      + (p+ya)*r/4 + (r+yb)*p/4 + p*r/32 ≤ 2*(553/58) := by
  try simp only [Jq, Kq, Gq]
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1:ℝ)/8)*yb + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-728:ℝ)/1269)*yb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-8900:ℝ)/23201)*yb + ((-112140:ℝ)/23201)), sq_nonneg ((1:ℝ)*yb + ((-1780:ℝ)/227))]

theorem cSI_Z (p r ya zb : ℝ) (hzb : 0 ≤ zb) :
    0 + 2*(p+r+ya) - p^2 - r^2 - ya^2 + p*ya + (p+ya)*r/4 + r*(p+zb)/4 + p*r/32
      ≤ 2*(553/58) + Hp zb := by
  have e1 := Hp_ge_ell zb hzb
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-512:ℝ)/3807)*zb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-44:ℝ)/861)*zb + ((-783:ℝ)/287)), sq_nonneg ((1:ℝ)*zb + ((-684:ℝ)/239)), e1]

theorem cSI_J (p r ya zb : ℝ) (hzb : 0 ≤ zb) :
    Jq ya + 2*(p+r+ya) - p^2 - r^2 - ya^2 + p*ya + (p+ya)*r/4 + r*(p+zb)/4 + p*r/32
      ≤ 2*(553/58) + Hp zb := by
  have e1 := Hp_ge_ell zb hzb
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-512:ℝ)/3807)*zb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-64:ℝ)/1137)*zb + ((-15912:ℝ)/4169)), sq_nonneg ((1:ℝ)*zb + ((-344:ℝ)/105)), e1]

theorem cSI_K (p r ya zb : ℝ) (hzb : 0 ≤ zb) :
    Kq ya + 2*(p+r+ya) - p^2 - r^2 - ya^2 + p*ya + (p+ya)*r/4 + r*(p+zb)/4 + p*r/32
      ≤ 2*(553/58) + Hp zb := by
  have e1 := Hp_ge_ell zb hzb
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-512:ℝ)/3807)*zb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-616:ℝ)/10785)*zb + ((-16038:ℝ)/3595)), sq_nonneg ((1:ℝ)*zb + ((-10512:ℝ)/2987)), e1]

theorem cSI_G (p r ya zb : ℝ) (hzb : 0 ≤ zb) :
    Gq ya + 2*(p+r+ya) - p^2 - r^2 - ya^2 + p*ya + (p+ya)*r/4 + r*(p+zb)/4 + p*r/32
      ≤ 2*(553/58) + Hp zb := by
  have e1 := Hp_ge_ell zb hzb
  try simp only [Jq, Kq, Gq] at *
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/2)*ya + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-352:ℝ)/1269)*ya + ((-512:ℝ)/3807)*zb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*ya + ((-4400:ℝ)/69603)*zb + ((-112140:ℝ)/23201)), sq_nonneg ((1:ℝ)*zb + ((-23512:ℝ)/6411)), e1]

theorem cII (p r za zb : ℝ) (hza : 0 ≤ za) (hzb : 0 ≤ zb) :
    2*(p+r) - p^2 - r^2 + p*(r+za)/4 + r*(p+zb)/4 + p*r/32 ≤ 2*(553/58) + Hp za + Hp zb := by
  have e1 := Hp_ge_ell za hza
  have e2 := Hp_ge_ell zb hzb
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-17:ℝ)/64)*r + ((-1:ℝ)/8)*za + ((-1):ℝ)), sq_nonneg ((1:ℝ)*r + ((-136:ℝ)/3807)*za + ((-512:ℝ)/3807)*zb + ((-64:ℝ)/47)), sq_nonneg ((1:ℝ)*za + ((-17:ℝ)/359)*zb + ((-648:ℝ)/359)), sq_nonneg ((1:ℝ)*zb + ((-36:ℝ)/19)), e1, e2]

theorem cPar (p q r : ℝ) :
    2*(p+q+r) - p^2 - q^2 - r^2 + p*q + 17*(p+q)*r/32 ≤ 2*(553/58) := by
  nlinarith [sq_nonneg ((1:ℝ)*p + ((-1:ℝ)/2)*q + ((-17:ℝ)/64)*r + ((-1):ℝ)), sq_nonneg ((1:ℝ)*q + ((-17:ℝ)/32)*r + ((-2):ℝ)), sq_nonneg ((1:ℝ)*r + ((-704:ℝ)/245))]

/-! ## The local inequalities in the form used by the assembly -/

/-- A block with two outputs and at most one input (`z = 0` if none). -/
theorem local_two_one (y1 y2 z : ℝ) (hz : 0 ≤ z) :
    0 ≤ 553/58 + (y1^2 + y2^2) - 2*(y1+y2) - ((y1+y2)^2 - (y1^2+y2^2))/2 - (y1+y2)*z/4
      - (Hp y1 + Hp y2) + Hp z := by
  rcases Hp_cases y1 with h1 | h1 | h1 | h1 <;> rcases Hp_cases y2 with h2 | h2 | h2 | h2
  · have key := l21_ZZ y1 y2 z hz; linarith [key, h1, h2]
  · have key := l21_ZJ y1 y2 z hz; linarith [key, h1, h2]
  · have key := l21_ZK y1 y2 z hz; linarith [key, h1, h2]
  · have key := l21_ZG y1 y2 z hz; linarith [key, h1, h2]
  · have key := l21_ZJ y2 y1 z hz; linarith [key, h1, h2]
  · have key := l21_JJ y1 y2 z hz; linarith [key, h1, h2]
  · have key := l21_JK y1 y2 z hz; linarith [key, h1, h2]
  · have key := l21_JG y1 y2 z hz; linarith [key, h1, h2]
  · have key := l21_ZK y2 y1 z hz; linarith [key, h1, h2]
  · have key := l21_JK y2 y1 z hz; linarith [key, h1, h2]
  · have key := l21_KK y1 y2 z hz; linarith [key, h1, h2]
  · have key := l21_KG y1 y2 z hz; linarith [key, h1, h2]
  · have key := l21_ZG y2 y1 z hz; linarith [key, h1, h2]
  · have key := l21_JG y2 y1 z hz; linarith [key, h1, h2]
  · have key := l21_KG y2 y1 z hz; linarith [key, h1, h2]
  · have key := l21_GG y1 y2 z hz; linarith [key, h1, h2]

/-- A block with one output and at most two inputs. -/
theorem local_one_two (y z1 z2 : ℝ) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    0 ≤ 553/58 + y^2 - 2*y - (y^2 - y^2)/2 - y*(z1+z2)/4 - Hp y + (Hp z1 + Hp z2) := by
  rcases Hp_cases y with h | h | h | h
  · have key := l12_Z y z1 z2 hz1 hz2; linarith [key, h]
  · have key := l12_J y z1 z2 hz1 hz2; linarith [key, h]
  · have key := l12_K y z1 z2 hz1 hz2; linarith [key, h]
  · have key := l12_G y z1 z2 hz1 hz2; linarith [key, h]

/-- Two blocks forming a reverse pair `a ⇄ b` (one edge each way, loads `p`, `r`); each block has
at most one further incidence: an output (`ya`, `yb`) or an input (`za`, `zb`). The potentials of
the two internal edges cancel. -/
theorem local_cluster (p r ya za yb zb : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hya : 0 ≤ ya) (hza : 0 ≤ za) (hyb : 0 ≤ yb) (hzb : 0 ≤ zb)
    (hA : ya = 0 ∨ za = 0) (hB : yb = 0 ∨ zb = 0) :
    0 ≤ (553/58 + (p^2 + ya^2) - 2*(p+ya) - ((p+ya)^2 - (p^2+ya^2))/2 - (p+ya)*(r+za)/4
          - p*r/64 - (Hp p + Hp ya) + (Hp r + Hp za))
      + (553/58 + (r^2 + yb^2) - 2*(r+yb) - ((r+yb)^2 - (r^2+yb^2))/2 - (r+yb)*(p+zb)/4
          - r*p/64 - (Hp r + Hp yb) + (Hp p + Hp zb)) := by
  have h0 := Hp_zero
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · have key := cII p r za zb hza hzb; linarith [key]
  · rcases Hp_cases yb with h | h | h | h
    · have key := cSI_Z r p yb za hza; linarith [key, h]
    · have key := cSI_J r p yb za hza; linarith [key, h]
    · have key := cSI_K r p yb za hza; linarith [key, h]
    · have key := cSI_G r p yb za hza; linarith [key, h]
  · rcases Hp_cases ya with h | h | h | h
    · have key := cSI_Z p r ya zb hzb; linarith [key, h]
    · have key := cSI_J p r ya zb hzb; linarith [key, h]
    · have key := cSI_K p r ya zb hzb; linarith [key, h]
    · have key := cSI_G p r ya zb hzb; linarith [key, h]
  · rcases Hp_cases ya with h1 | h1 | h1 | h1 <;> rcases Hp_cases yb with h2 | h2 | h2 | h2
    · have key := cSS_ZZ p r ya yb; linarith [key, h1, h2]
    · have key := cSS_ZJ p r ya yb; linarith [key, h1, h2]
    · have key := cSS_ZK p r ya yb; linarith [key, h1, h2]
    · have key := cSS_ZG p r ya yb; linarith [key, h1, h2]
    · have key := cSS_JZ p r ya yb; linarith [key, h1, h2]
    · have key := cSS_JJ p r ya yb; linarith [key, h1, h2]
    · have key := cSS_JK p r ya yb; linarith [key, h1, h2]
    · have key := cSS_JG p r ya yb; linarith [key, h1, h2]
    · have key := cSS_KZ p r ya yb; linarith [key, h1, h2]
    · have key := cSS_KJ p r ya yb; linarith [key, h1, h2]
    · have key := cSS_KK p r ya yb; linarith [key, h1, h2]
    · have key := cSS_KG p r ya yb; linarith [key, h1, h2]
    · have key := cSS_GZ p r ya yb; linarith [key, h1, h2]
    · have key := cSS_GJ p r ya yb; linarith [key, h1, h2]
    · have key := cSS_GK p r ya yb; linarith [key, h1, h2]
    · have key := cSS_GG p r ya yb; linarith [key, h1, h2]

/-- A reverse pair with a doubled edge `a → b` (loads `p`, `q`) and one edge `b → a` (load `r`). -/
theorem local_parallel (p q r : ℝ) :
    0 ≤ (553/58 + (p^2 + q^2) - 2*(p+q) - ((p+q)^2 - (p^2+q^2))/2 - (p+q)*r/4 - (p+q)*r/64
          - (Hp p + Hp q) + Hp r)
      + (553/58 + r^2 - 2*r - (r^2 - r^2)/2 - r*(p+q)/4 - r*(p+q)/64 - Hp r + (Hp p + Hp q)) := by
  have key := cPar p q r; linarith [key]

end PoissonReserve.Paper1.Gamma2
