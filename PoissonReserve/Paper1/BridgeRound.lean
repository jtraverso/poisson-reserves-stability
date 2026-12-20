module

public import Mathlib

/-!
# P6: integer arithmetic rounded upward

Nonnegative reals are bounded above by naturals at a fixed scale `S`: `x ≤ a / S`. Products and
powers are computed by `mulU` and `powU`, which round up, so the bound is preserved. This is the
arithmetic of the finite bridge reader.
-/

@[expose] public section


namespace PoissonReserve.Paper1.Round

/-- `⌈a b / S⌉`. -/
def mulU (S a b : ℕ) : ℕ := (a * b + S - 1) / S

/-- `a^n` at scale `S`, rounded up at every product. -/
def powU (S a : ℕ) : ℕ → ℕ
  | 0 => S
  | n + 1 => mulU S (powU S a n) a

/-- `x` is bounded by `a` at scale `S`. -/
def Up (S : ℕ) (x : ℝ) (a : ℕ) : Prop := x ≤ (a : ℝ) / S

theorem mulU_ge (S a b : ℕ) (hS : 0 < S) : ((a : ℝ) * b) / S ≤ mulU S a b := by
  unfold mulU
  have h := Nat.div_add_mod (a * b + S - 1) S
  have hm := Nat.mod_lt (a * b + S - 1) hS
  have h1 : a * b + S - 1 + 1 = a * b + S := by omega
  have key : a * b ≤ S * ((a * b + S - 1) / S) := by
    have : a * b + S - 1 < S * ((a * b + S - 1) / S) + S := by omega
    omega
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  rw [div_le_iff₀ hSr]
  have : ((a * b : ℕ) : ℝ) ≤ ((S * ((a * b + S - 1) / S) : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at this
  linarith

theorem Up.mul {S : ℕ} (hS : 0 < S) {x y : ℝ} {a b : ℕ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : Up S x a) (hy : Up S y b) : Up S (x * y) (mulU S a b) := by
  unfold Up at *
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : x * y ≤ (a : ℝ) / S * (b / S) :=
    mul_le_mul hx hy hy0 (le_trans hx0 hx)
  have h2 : (a : ℝ) / S * (b / S) ≤ ((a : ℝ) * b) / S / S := by
    rw [div_mul_div_comm, div_div]
  have h3 : ((a : ℝ) * b) / S / S ≤ (mulU S a b : ℝ) / S :=
    div_le_div_of_nonneg_right (mulU_ge S a b hS) hSr.le
  linarith

theorem Up.one {S : ℕ} (hS : 0 < S) : Up S 1 S := by
  unfold Up
  have : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [div_self this]

theorem Up.pow {S : ℕ} (hS : 0 < S) {x : ℝ} {a : ℕ} (hx0 : 0 ≤ x) (hx : Up S x a) :
    ∀ n, Up S (x ^ n) (powU S a n)
  | 0 => by simpa [powU] using Up.one hS
  | n + 1 => by
    rw [pow_succ]
    exact Up.mul hS (pow_nonneg hx0 n) hx0 (Up.pow hS hx0 hx n) hx

theorem Up.mono {S : ℕ} {x y : ℝ} {a : ℕ} (hxy : y ≤ x) (hx : Up S x a) : Up S y a :=
  le_trans hxy hx

theorem Up.le_nat {S : ℕ} {x : ℝ} {a b : ℕ} (hx : Up S x a) (hab : a ≤ b) : Up S x b := by
  unfold Up at *
  refine le_trans hx (div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg _))

/-- The upward rounding of a nonnegative rational: `⌈q S⌉`. -/
def ceilQ (S : ℕ) (q : ℚ) : ℕ := (q.num.toNat * S + q.den - 1) / q.den

theorem Up.ofCeil {S : ℕ} (hS : 0 < S) (q : ℚ) (hq : 0 ≤ q) : Up S (q : ℝ) (ceilQ S q) := by
  unfold Up Round.ceilQ
  have hd : 0 < q.den := q.den_pos
  have hn : 0 ≤ q.num := Rat.num_nonneg.2 hq
  set n := q.num.toNat with hndef
  have hnum : (q.num : ℝ) = n := by
    rw [hndef]; exact_mod_cast (Int.toNat_of_nonneg hn).symm
  have key : n * S ≤ q.den * ((n * S + q.den - 1) / q.den) := by
    have h := Nat.div_add_mod (n * S + q.den - 1) q.den
    have hm := Nat.mod_lt (n * S + q.den - 1) hd
    omega
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hdr : (0 : ℝ) < q.den := by exact_mod_cast hd
  have hqe : (q : ℝ) = (n : ℝ) / q.den := by
    rw [← hnum]; exact_mod_cast (Rat.num_div_den q).symm
  rw [hqe, le_div_iff₀ hSr, div_mul_eq_mul_div, div_le_iff₀ hdr]
  have : ((n * S : ℕ) : ℝ) ≤ ((q.den * ((n * S + q.den - 1) / q.den) : ℕ) : ℝ) := by
    exact_mod_cast key
  push_cast at this
  linarith

end PoissonReserve.Paper1.Round
