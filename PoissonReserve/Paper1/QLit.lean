module

public import Mathlib

/-!
# Cheap rational literals for kernel computation

`(a / b : ℚ)` makes the kernel run a division with normalization (several `gcd`s through the
`OfNat`/`Div` instances) every time the literal is reduced.  `qlit n d` checks once that `(n, d)`
is already normalized and returns the `Rat` structure directly; otherwise it falls back to `n / d`.
Either way `qlit n d = n / d` (`qlit_eq`), so it is only a different spelling of the same number.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-- The rational `n / d`, built directly when `(n, d)` is normalized. -/
def qlit (n : ℤ) (d : ℕ) : ℚ :=
  if h : d ≠ 0 ∧ n.natAbs.Coprime d then ⟨n, d, h.1, h.2⟩ else (n : ℚ) / d

theorem qlit_eq (n : ℤ) (d : ℕ) : qlit n d = (n : ℚ) / d := by
  unfold qlit
  split_ifs with h
  · have := Rat.num_div_den (⟨n, d, h.1, h.2⟩ : ℚ)
    exact this.symm
  · rfl

example : qlit 3 4 = 3 / 4 := by decide +kernel
example : qlit (-6) 4 = -3 / 2 := by decide +kernel

end PoissonReserve.Paper1
