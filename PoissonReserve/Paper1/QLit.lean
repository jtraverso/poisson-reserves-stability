module

public import Mathlib

/-!
# Cheap rational literals for kernel computation

`(a / b : ℚ)` makes the kernel run a division with normalization (several `gcd`s through the
`OfNat`/`Div` instances) every time the literal is reduced.  `qlit n d` checks once that `(n, d)`
is already normalized and returns the `Rat` structure directly; otherwise it falls back to `n / d`.
Either way `qlit n d = n / d` (`qlit_eq`), so it is only a different spelling of the same number.

The test is a closed `Bool` built from `Nat.gcd`, `Nat.beq` and `Nat.ble`, and the branch is a bare
recursor, so the kernel does not unfold any `Decidable` instance to read a literal.
-/

@[expose] public section


namespace PoissonReserve.Paper1

/-- `(n, d)` is a normalized fraction. -/
noncomputable def qlitOK (n : ℤ) (d : ℕ) : Bool :=
  Bool.rec false (Nat.ble 1 d)
    (Nat.beq (Nat.gcd (Int.rec (fun m => m) (fun m => Nat.succ m) n) d) 1)

theorem qlitOK_spec {n : ℤ} {d : ℕ} (h : qlitOK n d = true) :
    d ≠ 0 ∧ n.natAbs.Coprime d := by
  unfold qlitOK at h
  cases hb : Nat.beq (Nat.gcd (Int.rec (fun m => m) (fun m => Nat.succ m) n) d) 1 with
  | false => rw [hb] at h; simp at h
  | true =>
    rw [hb] at h
    have h1 : 1 ≤ d := Nat.le_of_ble_eq_true h
    refine ⟨by omega, ?_⟩
    have h2 := Nat.eq_of_beq_eq_true hb
    cases n <;> exact h2

/-- The rational `n / d`, built directly when `(n, d)` is normalized. -/
noncomputable def qlit (n : ℤ) (d : ℕ) : ℚ :=
  Bool.rec (motive := fun b => qlitOK n d = b → ℚ) (fun _ => (n : ℚ) / d)
    (fun h => ⟨n, d, (qlitOK_spec h).1, (qlitOK_spec h).2⟩) (qlitOK n d) rfl

theorem qlit_eq (n : ℤ) (d : ℕ) : qlit n d = (n : ℚ) / d := by
  have key : ∀ (b : Bool) (hb : qlitOK n d = b),
      (Bool.rec (motive := fun b => qlitOK n d = b → ℚ) (fun _ => (n : ℚ) / d)
        (fun h => ⟨n, d, (qlitOK_spec h).1, (qlitOK_spec h).2⟩) b hb : ℚ) = (n : ℚ) / d := by
    intro b hb
    cases b with
    | false => rfl
    | true =>
      exact (Rat.num_div_den (⟨n, d, (qlitOK_spec hb).1, (qlitOK_spec hb).2⟩ : ℚ)).symm
  exact key _ rfl

example : qlit 3 4 = 3 / 4 := by decide +kernel
example : qlit (-6) 4 = -3 / 2 := by decide +kernel

end PoissonReserve.Paper1
