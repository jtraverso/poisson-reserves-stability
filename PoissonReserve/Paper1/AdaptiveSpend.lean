module

public import PoissonReserve.Paper1.AdaptiveCredit

/-!
# P3: the reader's increments satisfy the adaptive spending inequality

The reader of the 09172–091755 closures uses at depth `a` the increments

* `β_a - β_{a+1} ≤ (n - a) c d / s²` with `d M² ≤ 1`,
* `α_a - α_{a+1} ≤ (H + X) B β_{a+1}` with `H ≤ F/M` (the `log`/`depth` variants; the basic
  `H = F (k - v) d` satisfies it, `basic_H_le`) and the curvature term `X ≤ F² (k-v)² B_min L_D / M³`,
  `L_D ≤ D s` (09175, «Curvatura de la pérdida logarítmica»).

`adaptive_spend` shows that these increments satisfy the spending hypothesis of `adaptive_state`.
-/

@[expose] public section


noncomputable section
namespace PoissonReserve.Paper1

/-- The basic compensation weight `F (k - v) d` is at most `F / M`. -/
theorem basic_H_le {F k v d M s Ka : ℝ} (hF : 0 ≤ F) (hs : 0 < s) (hK0 : 0 < Ka)
    (hkK : k * s ≤ Ka) (hKM : Ka ≤ s * M) (hv : 0 ≤ v) (hd0 : 0 ≤ d) (hd : d * M ^ 2 ≤ 1) :
    F * (k - v) * d ≤ F / M := by
  have hM : 0 < M := by
    have : 0 < s * M := by linarith
    exact pos_of_mul_pos_right this hs.le
  have hkM : k ≤ M := by
    have : k * s ≤ M * s := by linarith
    exact le_of_mul_le_mul_right this hs
  rw [le_div_iff₀ hM]
  have h1 : (k - v) * d * M ≤ M * d * M := by
    apply mul_le_mul_of_nonneg_right _ hM.le
    exact mul_le_mul_of_nonneg_right (by linarith) hd0
  have h2 : M * d * M = d * M ^ 2 := by ring
  have h3 : F * ((k - v) * d * M) ≤ F * 1 := mul_le_mul_of_nonneg_left (by linarith) hF
  linarith [show F * (k - v) * d * M = F * ((k - v) * d * M) by ring]

/-- **The tangent of `1/K` at `M`** (09175, «joint_capacity = depth»): if `K ≤ s u` and
`d M² ≤ 1`, then `F/M + F d (M - u) ≤ F s / K`. -/
theorem tangent_inv {Ka s M u d F : ℝ} (hK1 : 0 < Ka) (hs : 0 < s) (hKM : Ka ≤ s * M)
    (hKu : Ka ≤ s * u) (hd0 : 0 ≤ d) (hd : d * M ^ 2 ≤ 1) (hF : 0 ≤ F) :
    F / M + F * d * (M - u) ≤ F * (s / Ka) := by
  have hM : 0 < M := by
    have : 0 < s * M := by linarith
    exact pos_of_mul_pos_right this hs.le
  set K := Ka / s with hKdef
  have hK : 0 < K := div_pos hK1 hs
  have hKM' : K ≤ M := by rw [hKdef, div_le_iff₀ hs]; linarith
  have hKu' : K ≤ u := by rw [hKdef, div_le_iff₀ hs]; linarith
  have hsK : s / Ka = 1 / K := by rw [hKdef]; field_simp
  rw [hsK]
  have key : 1 / M + d * (M - u) ≤ 1 / K := by
    rcases le_or_gt u M with hu | hu
    · have h1 : d * (M - u) ≤ (M - u) / M ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.2 hu)]
      have h2 : (M - u) / M ^ 2 ≤ (M - K) / M ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h3 : 1 / M + (M - K) / M ^ 2 ≤ 1 / K := by
        rw [div_add_div _ _ hM.ne' (by positivity), div_le_div_iff₀ (by positivity) hK]
        nlinarith [sq_nonneg (M - K), hM, hK]
      linarith
    · have h1 : d * (M - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0 (by linarith)
      have h2 : 1 / M ≤ 1 / K := one_div_le_one_div_of_le hK hKM'
      linarith
  have := mul_le_mul_of_nonneg_left key hF
  calc F / M + F * d * (M - u) = F * (1 / M + d * (M - u)) := by ring
    _ ≤ F * (1 / K) := this

/-- **Spending inequality from the reader's increments.** -/
theorem adaptive_spend {n p Ka s M k v B Bmin LD c F β1 d dβ dα H X u : ℝ}
    (hn : 0 < n) (hp : 0 ≤ p) (hK1 : 1 < Ka) (hs : 0 < s) (hKM : Ka ≤ s * M)
    (hkK : k * s ≤ Ka) (hvs : 1 ≤ v * s) (hkv : v ≤ k)
    (hc : 0 ≤ c) (hF : 0 ≤ F) (hβ1 : 0 ≤ β1) (hBm : Bmin ≤ B) (hBmin : 0 ≤ Bmin)
    (hLD0 : 0 ≤ LD) (hLD : LD ≤ β1 / n * s) (hd0 : 0 ≤ d) (hd : d * M ^ 2 ≤ 1)
    (hdβ : dβ ≤ n * (c * d) / s ^ 2) (hKu : Ka ≤ s * u) (hH : H ≤ F / M + F * d * (M - u))
    (hX : X ≤ F ^ 2 * (k - v) ^ 2 * Bmin * LD / M ^ 3)
    (hdα : dα ≤ (H + X) * B * β1) :
    dβ * p + dα ≤ n * ((c * p + F * (β1 / n) * (Ka - 1) * B * s) / (Ka * (Ka - 1)) +
      ((F * (β1 / n) * (Ka - 1) * B * s) ^ 2 + 2 * (c * p) * (F * (β1 / n) * (Ka - 1) * B * s))
        / Ka ^ 3) := by
  have hK0 : 0 < Ka := by linarith
  have hKm1 : 0 < Ka - 1 := by linarith
  have hM : 0 < M := by
    have : 0 < s * M := by linarith
    exact pos_of_mul_pos_right this hs.le
  have hB : 0 ≤ B := hBmin.trans hBm
  have hBβ : 0 ≤ B * β1 := mul_nonneg hB hβ1
  set qv := F * (β1 / n) * (Ka - 1) * B * s with hqv
  have hq0 : 0 ≤ qv := by
    have : 0 ≤ β1 / n := div_nonneg hβ1 hn.le
    positivity
  -- (i) the private term
  have hi : dβ * p ≤ n * (c * p / (Ka * (Ka - 1))) := by
    have hKs : Ka ^ 2 ≤ (s * M) ^ 2 := pow_le_pow_left₀ hK0.le hKM 2
    have hds : d * (Ka * (Ka - 1)) ≤ s ^ 2 := by
      have e1 : d * (Ka * (Ka - 1)) ≤ d * Ka ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hd0
      have e2 : d * Ka ^ 2 ≤ d * (s * M) ^ 2 := mul_le_mul_of_nonneg_left hKs hd0
      have e3 : d * (s * M) ^ 2 = (d * M ^ 2) * s ^ 2 := by ring
      have e4 : (d * M ^ 2) * s ^ 2 ≤ 1 * s ^ 2 :=
        mul_le_mul_of_nonneg_right hd (sq_nonneg s)
      linarith
    have hfrac : d / s ^ 2 ≤ 1 / (Ka * (Ka - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hncp : 0 ≤ n * c * p := by positivity
    calc dβ * p ≤ n * (c * d) / s ^ 2 * p := mul_le_mul_of_nonneg_right hdβ hp
      _ = n * c * p * (d / s ^ 2) := by ring
      _ ≤ n * c * p * (1 / (Ka * (Ka - 1))) := mul_le_mul_of_nonneg_left hfrac hncp
      _ = n * (c * p / (Ka * (Ka - 1))) := by ring
  -- (ii) the compensation
  have hii : H * B * β1 ≤ n * (qv / (Ka * (Ka - 1))) := by
    have e : n * (qv / (Ka * (Ka - 1))) = F * β1 * B * (s / Ka) := by
      rw [hqv]; field_simp
    have hHt : H ≤ F * (s / Ka) := hH.trans (tangent_inv hK0 hs hKM hKu hd0 hd hF)
    rw [e]
    calc H * B * β1 ≤ F * (s / Ka) * B * β1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hHt hB) hβ1
      _ = F * β1 * B * (s / Ka) := by ring
  -- (iii) the curvature
  have hiii : X * B * β1 ≤ n * (qv ^ 2 / Ka ^ 3) := by
    set t := β1 / n * s with ht
    have e : n * (qv ^ 2 / Ka ^ 3) = F ^ 2 * β1 * t * ((Ka - 1) ^ 2 * (B * B)) * s / Ka ^ 3 := by
      rw [hqv, ht]; field_simp
    have hks : 0 ≤ (k - v) * s := mul_nonneg (by linarith) hs.le
    have hkK1 : (k - v) * s ≤ Ka - 1 := by nlinarith
    have hlow : F ^ 2 * (k - v) ^ 2 * Bmin * LD / M ^ 3 * B * β1 =
        F ^ 2 * β1 * LD * (((k - v) * s) ^ 2 * (B * Bmin)) * s / (s * M) ^ 3 := by
      field_simp
    rw [e]
    calc X * B * β1 ≤ F ^ 2 * (k - v) ^ 2 * Bmin * LD / M ^ 3 * B * β1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hB) hβ1
      _ = F ^ 2 * β1 * LD * (((k - v) * s) ^ 2 * (B * Bmin)) * s / (s * M) ^ 3 := hlow
      _ ≤ F ^ 2 * β1 * t * ((Ka - 1) ^ 2 * (B * B)) * s / Ka ^ 3 := by
          have hKs3 : Ka ^ 3 ≤ (s * M) ^ 3 := pow_le_pow_left₀ hK0.le hKM 3
          have hnum : F ^ 2 * β1 * LD * (((k - v) * s) ^ 2 * (B * Bmin)) * s ≤
              F ^ 2 * β1 * t * ((Ka - 1) ^ 2 * (B * B)) * s := by
            gcongr
          calc F ^ 2 * β1 * LD * (((k - v) * s) ^ 2 * (B * Bmin)) * s / (s * M) ^ 3
              ≤ F ^ 2 * β1 * t * ((Ka - 1) ^ 2 * (B * B)) * s / (s * M) ^ 3 :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ F ^ 2 * β1 * t * ((Ka - 1) ^ 2 * (B * B)) * s / Ka ^ 3 := by
                apply div_le_div_of_nonneg_left _ (by positivity) hKs3
                have : 0 ≤ t := by rw [ht]; positivity
                positivity
  -- (iv) the cross term is nonnegative
  have hiv : 0 ≤ n * (2 * (c * p) * qv / Ka ^ 3) := by positivity
  have hsplit : n * ((c * p + qv) / (Ka * (Ka - 1)) + (qv ^ 2 + 2 * (c * p) * qv) / Ka ^ 3) =
      n * (c * p / (Ka * (Ka - 1))) + n * (qv / (Ka * (Ka - 1))) + n * (qv ^ 2 / Ka ^ 3) +
        n * (2 * (c * p) * qv / Ka ^ 3) := by ring
  rw [hsplit]
  have hα' : dα ≤ H * B * β1 + X * B * β1 := by linarith [show (H + X) * B * β1 = H * B * β1 + X * B * β1 by ring]
  linarith

end PoissonReserve.Paper1
